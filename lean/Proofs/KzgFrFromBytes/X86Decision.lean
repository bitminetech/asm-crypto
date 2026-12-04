import Proofs.KzgFrFromBytes.X86Compare
import Proofs.ModularAdd.X86AddEffect

namespace Crypto.Kzg.FrFromBytes.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read64)

private def compared (s : Cpu) (carry : Bool) (limb site loadWidth : Nat) : Cpu :=
  execute (compareWord (if carry then .sbb else .sub) limb site loadWidth) s

private def borrowAfter (s : Cpu) (base : Val) (off : Nat) (carry : Bool) : Bool :=
  (subWord (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 off))
    (s.mem.readSize .q (modulusAddress base + BitVec.ofNat 64 off)) carry).2

private theorem borrow_stable {s out : Cpu} {base : Val} {limb site : Nat} {carry : Bool}
    (done : WordComparison s out base limb site carry) (off : Nat) (incoming : Bool) :
    borrowAfter out base off incoming = borrowAfter s base off incoming := by
  simp only [borrowAfter, done.memory, done.stack]

structure Comparison (s out : Cpu) (base : Val) : Prop where
  borrowResult : out.flags.cf = (subLimbs (readLimbs s.mem (s.regs.get .rsp)) (readLimbs s.mem (modulusAddress base))).2
  memory : out.mem = s.mem
  pc : out.rip = base + 110#64
  live : out.ms = none
  registers : ∀ r : GPR, r ≠ .rax → out.regs.get r = s.regs.get r

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem compare_effect (s : Cpu) (base : Val) (start : s.rip = base + 63#64) (live : s.ms = none) :
    Comparison s (execute compareLimbs s) base := by
  rw [compareLimbs, execute_append, execute_append, execute_append]
  let a := compared s false 0 67 4
  let b := compared a true 8 79 5
  let c := compared b true 16 91 5
  let d := compared c true 24 103 5
  change Comparison s d base
  have site0 : s.rip + BitVec.ofNat 64 4 = base + BitVec.ofNat 64 67 := by
    rw [start, BitVec.add_assoc]; rfl
  have h0 : WordComparison s a base 0 67 false := word_compare s base 0 67 4 false site0 (by decide) live
  have i0 : a.flags.cf = borrowAfter s base 0 false := h0.result
  have site1 : a.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 79 := by
    rw [show a.rip = _ from h0.pc, BitVec.add_assoc]; rfl
  have h1 : WordComparison a b base 8 79 a.flags.cf := word_compare a base 8 79 5 true site1 (by decide) h0.live
  have i1 : b.flags.cf = borrowAfter s base 8 (borrowAfter s base 0 false) := by
    have eq : b.flags.cf = borrowAfter a base 8 a.flags.cf := h1.result
    rw [eq, i0, borrow_stable h0]
  have site2 : b.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 91 := by
    rw [show b.rip = _ from h1.pc, BitVec.add_assoc]; rfl
  have h2 : WordComparison b c base 16 91 b.flags.cf := word_compare b base 16 91 5 true site2 (by decide) h1.live
  have i2 : c.flags.cf = borrowAfter s base 16 (borrowAfter s base 8 (borrowAfter s base 0 false)) := by
    have eq : c.flags.cf = borrowAfter b base 16 b.flags.cf := h2.result
    rw [eq, i1, borrow_stable h1, borrow_stable h0]
  have site3 : c.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 103 := by
    rw [show c.rip = _ from h2.pc, BitVec.add_assoc]; rfl
  have h3 : WordComparison c d base 24 103 c.flags.cf := word_compare c base 24 103 5 true site3 (by decide) h2.live
  constructor
  · have eq : d.flags.cf = borrowAfter c base 24 c.flags.cf := h3.result
    rw [eq, i2, borrow_stable h2, borrow_stable h1, borrow_stable h0]
    simp only [borrowAfter, readLimbs, subLimbs, BitVec.add_zero, byteView_read64]
  · exact h3.memory.trans (h2.memory.trans (h1.memory.trans h0.memory))
  · exact h3.pc
  · exact h3.live
  · intro r apart
    exact (h3.preserved r apart).trans ((h2.preserved r apart).trans ((h1.preserved r apart).trans (h0.preserved r apart)))

theorem test_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 41#64) = true) :
    step test s = {s with rip := s.rip +
      (if s.flags.cf then 2#64 else BitVec.ofNat 64 (x86RejectOffset - x86CompareOffset))} := by
  cases carry : s.flags.cf <;> simp [test, step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, carry, Cpu.setRipChecked, target,
    Cpu.setRip, x86RejectOffset, x86CompareOffset, BitVec.add_assoc]

end Crypto.Kzg.FrFromBytes.X86_64
