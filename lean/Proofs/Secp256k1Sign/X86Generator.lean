import Proofs.Secp256k1Sign.X86PointContext

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Secp256k1 (Fn)
open X86
open Crypto.X86_64 (byteView)
open Crypto.Baseline (Authority)

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000
attribute [local irreducible] pointEntry pointSetup pointEvents generatorX PointMul.reference

structure GeneratorStart (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (k : Fn) : Prop where
  context : PointContext os base a (s.regs.get .rsp) s
  pc : s.rip = base + BitVec.ofNat 64 (pointOffset true)
  live : s.ms = none
  generator : ConstantSlots (byteView s.mem) (s.regs.get .rsp)
  scalar : (readLimbs (byteView s.mem) (s.regs.get .rsp + 488#64)).value = k.val

inductive GeneratorPath (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (k : Fn) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {u t first second} (start : GeneratorStart os base a s k)
      (mul : Multiply.Path os base a s k.val first u)
      (affine : Affine.Path os base a u (PointMul.reference k.val PublicKey.generator) second t) :
    GeneratorPath os base a s k ((pointEvents os true s ++ first) ++ (pointEvents os false u ++ second)) t

structure Generated (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s t : Cpu) (k : Fn) : Prop where
  context : PointContext os base a (t.regs.get .rsp) t
  pc : t.rip = base + 1417#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  valid : t.regs.get .rbp = s.regs.get .rbp
  winner : t.regs.get .r12 = s.regs.get .r12
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15
  output : t.regs.get .r14 = s.regs.get .r14
  value : (readLimbs (byteView t.mem) (t.regs.get .rsp + 712#64)).value = generatorX k
  stable : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920
  retain : ∃ mid : Arm64.Memory, BufferUpdate (byteView s.mem) mid (s.regs.get .rsp) 920 616 96 ∧
    BufferUpdate mid (byteView t.mem) (s.regs.get .rsp) 920 712 64

variable {os base a b s t k l events}

theorem GeneratorStart.first (h : GeneratorStart os base a s k) :
    Multiply.Ready os base a s k.val :=
  h.context.multiply h.live h.pc h.generator h.scalar

theorem GeneratorStart.paired (h : GeneratorStart os base a s k) (g : GeneratorStart os base b t l)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v events, GeneratorPath os base a s k events u ∧ GeneratorPath os base b t l events v := by
  obtain ⟨u,v,first,left,right,one⟩ := Multiply.paired h.first g.first sp
  have eq := left.back.stack.trans (sp.trans right.back.stack.symm)
  obtain ⟨outA,outB,second,last,other,two⟩ := Affine.paired (h.context.normalize left) (g.context.normalize right) eq
  refine ⟨outA,outB,_,.run h left last,?_⟩
  rw [one,two]
  exact .run g right other

theorem GeneratorPath.result (p : GeneratorPath os base a s k events t) : Generated os base a s t k := by
  cases p with
  | @run u _ first second h mul affine =>
    have a := mul.back
    have b := affine.back
    have keep := affine.update
    rw [a.stack] at keep
    have outside : Stable (byteView s.mem) (byteView u.mem) (s.regs.get .rsp) 920 := mul.update.outside
    exact {
      context := (h.context.after_mul mul).after_affine affine
      pc := b.pc
      stack := b.stack.trans a.stack
      live := b.live
      direction := b.direction.trans a.direction
      valid := b.valid.trans a.valid
      winner := b.winner.trans a.winner
      counter := b.counter.trans a.counter
      pool := b.pool.trans a.pool
      output := b.output.trans a.output
      value := by rw [b.stack,generatorX]; exact affine.value
      stable := outside.trans keep.outside
      retain := ⟨_,mul.update,keep⟩ }

theorem Generated.frame (h : Generated os base a s t k)
    {d e : Nat} (initial : SigningFrame (byteView s.mem) (s.regs.get .rsp) d e) :
    SigningFrame (byteView t.mem) (t.regs.get .rsp) d e := by
  obtain ⟨_,one,two⟩ := h.retain
  rw [h.stack]
  exact two.signing (by decide) (one.signing (by decide) initial)

theorem Generated.slots (h : Generated os base a s t k)
    {z : Slots} (initial : SlotsAt (byteView s.mem) (s.regs.get .rsp) z) : SlotsAt (byteView t.mem) (t.regs.get .rsp) z := by
  obtain ⟨_,one,two⟩ := h.retain
  rw [h.stack]
  exact two.slots (by decide) (one.slots (by decide) initial)

theorem Generated.mac (h : Generated os base a s t k)
    {key value tail : ByteArray} (initial : MacState (byteView s.mem) (s.regs.get .rsp) key value tail) :
    MacState (byteView t.mem) (t.regs.get .rsp) key value tail := by
  obtain ⟨_,one,two⟩ := h.retain
  rw [h.stack]
  exact two.mac (by decide) (one.mac (by decide) initial)

end Crypto.Secp256k1.Sign.X86_64
