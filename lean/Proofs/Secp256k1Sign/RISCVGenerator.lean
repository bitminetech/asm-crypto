import Proofs.Secp256k1Sign.RISCVPointContext

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Secp256k1 (Fn)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000
attribute [local irreducible] pointEntry pointSetup pointEvents generatorX PointMul.reference

structure GeneratorStart (base : BitVec 64) (s : CPU) (k : Fn) : Prop where
  context : PointContext base (s.reg 2) s
  pc : s.pc = base + BitVec.ofNat 64 (pointOffset true)
  generator : ConstantSlots s.mem (s.reg 2)
  scalar : (readLimbs s.mem (s.reg 2 + 488#64)).value = k.val

inductive GeneratorPath (base : BitVec 64) (s : CPU) (k : Fn) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {u t first second} (start : GeneratorStart base s k)
      (mul : Multiply.Path base s k.val first u)
      (affine : Affine.Path base u (PointMul.reference k.val PublicKey.generator) second t) :
    GeneratorPath base s k ((pointEvents true s ++ first) ++ (pointEvents false u ++ second)) t

structure Generated (base : BitVec 64) (s t : CPU) (k : Fn) : Prop where
  context : PointContext base (t.reg 2) t
  pc : t.pc = base + 2034#64
  stack : t.reg 2 = s.reg 2
  valid : t.reg 22 = s.reg 22
  winner : t.reg 20 = s.reg 20
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25
  output : t.reg 19 = s.reg 19
  value : (readLimbs t.mem (t.reg 2 + 712#64)).value = generatorX k
  stable : Stable s.mem t.mem (s.reg 2) 992
  retain : ∃ mid : Arm64.Memory, BufferUpdate s.mem mid (s.reg 2) 992 616 96 ∧
    BufferUpdate mid t.mem (s.reg 2) 992 712 64

variable {base s t k l events}

theorem GeneratorStart.first (h : GeneratorStart base s k) :
    Multiply.Ready base s k.val :=
  h.context.multiply h.pc h.generator h.scalar

theorem GeneratorStart.paired (h : GeneratorStart base s k) (g : GeneratorStart base t l)
    (sp : s.reg 2 = t.reg 2) :
    ∃ u v events, GeneratorPath base s k events u ∧ GeneratorPath base t l events v := by
  obtain ⟨u,v,first,left,right,one⟩ := Multiply.paired h.first g.first sp
  have eq := left.back.stack.trans (sp.trans right.back.stack.symm)
  obtain ⟨outA,outB,second,last,other,two⟩ := Affine.paired (h.context.normalize left) (g.context.normalize right) eq
  refine ⟨outA,outB,_,.run h left last,?_⟩
  rw [one,two]
  exact .run g right other

theorem GeneratorPath.result (p : GeneratorPath base s k events t) : Generated base s t k := by
  cases p with
  | @run u _ first second h mul affine =>
    have a := mul.back
    have b := affine.back
    have keep := affine.update
    rw [a.stack] at keep
    have outside : Stable s.mem u.mem (s.reg 2) 992 := mul.update.outside
    exact {
      context := (h.context.after_mul mul).after_affine affine
      pc := b.pc
      stack := b.stack.trans a.stack
      valid := b.valid.trans a.valid
      winner := b.winner.trans a.winner
      counter := b.counter.trans a.counter
      pool := b.pool.trans a.pool
      output := b.output.trans a.output
      value := by rw [b.stack,generatorX]; exact affine.value
      stable := outside.trans keep.outside
      retain := ⟨_,mul.update,keep⟩ }

theorem Generated.frame (h : Generated base s t k)
    {d e : Nat} (initial : SigningFrame s.mem (s.reg 2) d e) :
    SigningFrame t.mem (t.reg 2) d e := by
  obtain ⟨_,one,two⟩ := h.retain
  rw [h.stack]
  exact two.signing (by decide) (one.signing (by decide) initial)

theorem Generated.slots (h : Generated base s t k)
    {z : Slots} (initial : SlotsAt s.mem (s.reg 2) z) : SlotsAt t.mem (t.reg 2) z := by
  obtain ⟨_,one,two⟩ := h.retain
  rw [h.stack]
  exact two.slots (by decide) (one.slots (by decide) initial)

theorem Generated.mac (h : Generated base s t k)
    {key value tail : ByteArray} (initial : MacState s.mem (s.reg 2) key value tail) :
    MacState t.mem (t.reg 2) key value tail := by
  obtain ⟨_,one,two⟩ := h.retain
  rw [h.stack]
  exact two.mac (by decide) (one.mac (by decide) initial)

end Crypto.Secp256k1.Sign.RISCV64
