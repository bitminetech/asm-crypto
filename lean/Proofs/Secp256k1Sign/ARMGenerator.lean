import Proofs.Secp256k1Sign.ARMPointContext

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Secp256k1 (Fn)
open Arm64 (State)

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000
attribute [local irreducible] pointEntry pointSetup pointEvents generatorX PointMul.reference

structure GeneratorStart (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (k : Fn) : Prop where
  context : PointContext os base (s.sp) s
  pc : s.pc = base + BitVec.ofNat 64 (pointOffset true)
  live : s.status = .Running
  generator : ConstantSlots s.mem (s.sp)
  scalar : (readLimbs s.mem (s.sp + 488#64)).value = k.val

inductive GeneratorPath (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (k : Fn) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {u t first second} (start : GeneratorStart os base s k)
      (mul : Multiply.Path os base s k.val first u)
      (affine : Affine.Path os base u (PointMul.reference k.val PublicKey.generator) second t) :
    GeneratorPath os base s k ((pointEvents os true s ++ first) ++ (pointEvents os false u ++ second)) t

structure Generated (os : SignImage.ARM64.System) (base : BitVec 64) (s t : State) (k : Fn) : Prop where
  context : PointContext os base (t.sp) t
  pc : t.pc = base + 908#64
  stack : t.sp = s.sp
  live : t.status = .Running
  ptr : t.readReg64 .x19 = s.sp + 776#64
  valid : t.readReg64 .x22 = s.readReg64 .x22
  winner : t.readReg64 .x23 = s.readReg64 .x23
  counter : t.readReg64 .x24 = s.readReg64 .x24
  pool : t.readReg64 .x26 = s.readReg64 .x26
  output : t.readReg64 .x21 = s.readReg64 .x21
  platform : t.readReg64 .x18 = s.readReg64 .x18
  value : (readLimbs t.mem (t.sp + 712#64)).value = generatorX k
  stable : Stable s.mem t.mem (s.sp) 928
  retain : ∃ mid : Arm64.Memory, BufferUpdate s.mem mid (s.sp) 928 616 96 ∧
    BufferUpdate mid t.mem (s.sp) 928 712 64

variable {os base s t k l events}

theorem GeneratorStart.first (h : GeneratorStart os base s k) :
    Multiply.Ready os base s k.val :=
  h.context.multiply h.live h.pc h.generator h.scalar

theorem GeneratorStart.paired (h : GeneratorStart os base s k) (g : GeneratorStart os base t l)
    (sp : s.sp = t.sp) :
    ∃ u v events, GeneratorPath os base s k events u ∧ GeneratorPath os base t l events v := by
  obtain ⟨u,v,first,left,right,one⟩ := Multiply.paired h.first g.first sp
  have eq := left.back.stack.trans (sp.trans right.back.stack.symm)
  obtain ⟨outA,outB,second,last,other,two⟩ := Affine.paired (h.context.normalize left) (g.context.normalize right) eq
  refine ⟨outA,outB,_,.run h left last,?_⟩
  rw [one,two]
  exact .run g right other

theorem GeneratorPath.result (p : GeneratorPath os base s k events t) : Generated os base s t k := by
  cases p with
  | @run u _ first second h mul affine =>
    have a := mul.back
    have b := affine.back
    have keep := affine.update
    rw [a.stack] at keep
    have outside : Stable s.mem u.mem (s.sp) 928 := mul.update.outside
    exact {
      context := (h.context.after_mul mul).after_affine affine
      pc := b.pc
      stack := b.stack.trans a.stack
      live := b.live
      ptr := b.ptr.trans a.ptr
      valid := b.valid.trans a.valid
      winner := b.winner.trans a.winner
      counter := b.counter.trans a.counter
      pool := b.pool.trans a.pool
      output := b.output.trans a.output
      platform := b.platform.trans a.platform
      value := by rw [b.stack,generatorX]; exact affine.value
      stable := outside.trans keep.outside
      retain := ⟨_,mul.update,keep⟩ }

theorem Generated.frame (h : Generated os base s t k)
    {d e : Nat} (initial : SigningFrame s.mem (s.sp) d e) :
    SigningFrame t.mem (t.sp) d e := by
  obtain ⟨_,one,two⟩ := h.retain
  rw [h.stack]
  exact two.signing (by decide) (one.signing (by decide) initial)

theorem Generated.slots (h : Generated os base s t k)
    {z : Slots} (initial : SlotsAt s.mem (s.sp) z) : SlotsAt t.mem (t.sp) z := by
  obtain ⟨_,one,two⟩ := h.retain
  rw [h.stack]
  exact two.slots (by decide) (one.slots (by decide) initial)

theorem Generated.mac (h : Generated os base s t k)
    {key value tail : ByteArray} (initial : MacState s.mem (s.sp) key value tail) :
    MacState t.mem (t.sp) key value tail := by
  obtain ⟨_,one,two⟩ := h.retain
  rw [h.stack]
  exact two.mac (by decide) (one.mac (by decide) initial)

end Crypto.Secp256k1.Sign.ARM64
