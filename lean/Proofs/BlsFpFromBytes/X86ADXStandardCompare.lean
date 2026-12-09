import Proofs.BlsFpFromBytes.X86ADXStandardCode
import Proofs.BlsFpSub.WordBridge
import Proofs.BlsFpMul.X86Call
import Proofs.ModularAdd.X86Subtract
import Proofs.Poly1305.X86AeadCode

namespace Crypto.BlsFpFromBytes.StandardADXX86_64

open X86
open Crypto.BlsFpFromBytes.StandardAccelerated
open Crypto.P256.ModAdd (subWord)
open Crypto.BlsFpNeg (subLimbs)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord execute_append)
open Crypto.X86_64 (byteView_read64)

def modulusAddress (base : Val) : Val := base + BitVec.ofNat 64 (x86PoolDelta)

structure WordComparison (s out : Cpu) (base : Val) (limb site : Nat) (borrow : Bool) : Prop where
  result : out.flags.cf = (subWord (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 limb))
    (s.mem.readSize .q (modulusAddress base + BitVec.ofNat 64 limb)) borrow).2
  pc : out.rip = base + BitVec.ofNat 64 (site + 7)
  memory : out.mem = s.mem
  stack : out.regs.get .rsp = s.regs.get .rsp
  preserved : ∀ r ≠ .rax, out.regs.get r = s.regs.get r
  live : out.ms = none

theorem word_load (s : Cpu) (off len : Nat) (live : s.ms = none) :
    step (loadWord .rax .rsp (BitVec.ofNat 64 off) len) s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 off))
      rip := s.rip + BitVec.ofNat 64 len} := by
  rw [loadWord, step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.getReg, Value.writeView, Ea.addr, Ea.offset, fromReg]

theorem rip_address (base : Val) (limb site : Nat) (within : site + 7 ≤ x86PoolDelta + limb) :
    base + BitVec.ofNat 64 site + BitVec.ofNat 64 7 + BitVec.ofNat 64 (x86PoolDelta + limb - (site + 7)) =
      modulusAddress base + BitVec.ofNat 64 limb := by
  simp only [modulusAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  change base + BitVec.ofNat 64 (site + 7 + (x86PoolDelta + limb - (site + 7))) =
    base + BitVec.ofNat 64 (x86PoolDelta + limb)
  have shifted : site + 7 + (x86PoolDelta + limb - (site + 7)) = x86PoolDelta + limb := by omega
  rw [shifted]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem word_compare (s : Cpu) (base : Val) (limb site loadWidth : Nat) (useCarry : Bool)
    (pc : s.rip + BitVec.ofNat 64 loadWidth = base + BitVec.ofNat 64 site)
    (within : site + 7 ≤ x86PoolDelta + limb) (live : s.ms = none) :
    WordComparison s (execute (compareWord (if useCarry then .sbb else .sub) limb site loadWidth) s)
      base limb site (if useCarry then s.flags.cf else false) := by
  have address := rip_address base limb site within
  simp only [BitVec.add_assoc] at address
  change base + (BitVec.ofNat 64 site + (7#64 + BitVec.ofNat 64
    (x86PoolDelta + limb - (site + 7)))) = _ at address
  cases useCarry <;> simp only [compareWord, Bool.false_eq_true, Bool.true_eq, if_true, if_false,
    execute, List.foldl_cons, List.foldl_nil, word_load _ _ _ live]
  · rw [step_sub_operand]
    case live => exact live
    case unlocked => simp [Op.lockIllegal, Op.anyLocked, Operand.locked]
    constructor <;> simp [Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.getReg, Ea.addr, Ea.offset,
      Regs.get_set_same, Regs.get_set_ne, Value.writeView, Value.trunc, sub_borrow, live,
      pc, address, BitVec.ofNat_add, BitVec.add_assoc]
    intro r different
    simp [Regs.get_set_ne, different, Ne.symm different]
  · rw [step_sbb_operand]
    case live => exact live
    case unlocked => simp [Op.lockIllegal, Op.anyLocked, Operand.locked]
    constructor <;> simp [Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.getReg, Ea.addr, Ea.offset,
      Regs.get_set_same, Regs.get_set_ne, Value.writeView, Value.trunc, sbb_borrow, live,
      pc, address, BitVec.ofNat_add, BitVec.add_assoc]
    intro r different
    simp [Regs.get_set_ne, different, Ne.symm different]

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
  pc : out.rip = base + 158#64
  live : out.ms = none
  registers : ∀ r : GPR, r ≠ .rax → out.regs.get r = s.regs.get r

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem compare_effect (s : Cpu) (base : Val) (start : s.rip = base + 87#64) (live : s.ms = none) :
    Comparison s (execute compareLimbs s) base := by
  rw [compareLimbs, execute_append, execute_append, execute_append, execute_append, execute_append]
  let a := compared s false 0 91 4
  let b := compared a true 8 103 5
  let c := compared b true 16 115 5
  let d := compared c true 24 127 5
  let e := compared d true 32 139 5
  let f := compared e true 40 151 5
  change Comparison s f base
  have site0 : s.rip + BitVec.ofNat 64 4 = base + BitVec.ofNat 64 91 := by
    rw [start, BitVec.add_assoc]
    rfl
  have h0 : WordComparison s a base 0 91 false :=
    word_compare s base 0 91 4 false site0 (by decide) live
  have i0 : a.flags.cf = borrowAfter s base 0 (false) := h0.result
  have site1 : a.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 103 := by
    rw [show a.rip = _ from h0.pc, BitVec.add_assoc]
    rfl
  have h1 : WordComparison a b base 8 103 a.flags.cf :=
    word_compare a base 8 103 5 true site1 (by decide) h0.live
  have i1 : b.flags.cf = borrowAfter s base 8 (borrowAfter s base 0 (false)) := by
    have eq : b.flags.cf = borrowAfter a base 8 a.flags.cf := h1.result
    rw [eq, i0, borrow_stable h0]
  have site2 : b.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 115 := by
    rw [show b.rip = _ from h1.pc, BitVec.add_assoc]
    rfl
  have h2 : WordComparison b c base 16 115 b.flags.cf :=
    word_compare b base 16 115 5 true site2 (by decide) h1.live
  have i2 : c.flags.cf = borrowAfter s base 16 (borrowAfter s base 8 (borrowAfter s base 0 (false))) := by
    have eq : c.flags.cf = borrowAfter b base 16 b.flags.cf := h2.result
    rw [eq, i1, borrow_stable h1, borrow_stable h0]
  have site3 : c.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 127 := by
    rw [show c.rip = _ from h2.pc, BitVec.add_assoc]
    rfl
  have h3 : WordComparison c d base 24 127 c.flags.cf :=
    word_compare c base 24 127 5 true site3 (by decide) h2.live
  have i3 : d.flags.cf = borrowAfter s base 24 (borrowAfter s base 16 (borrowAfter s base 8 (borrowAfter s base 0 (false)))) := by
    have eq : d.flags.cf = borrowAfter c base 24 c.flags.cf := h3.result
    rw [eq, i2, borrow_stable h2, borrow_stable h1, borrow_stable h0]
  have site4 : d.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 139 := by
    rw [show d.rip = _ from h3.pc, BitVec.add_assoc]
    rfl
  have h4 : WordComparison d e base 32 139 d.flags.cf :=
    word_compare d base 32 139 5 true site4 (by decide) h3.live
  have i4 : e.flags.cf = borrowAfter s base 32 (borrowAfter s base 24 (borrowAfter s base 16 (borrowAfter s base 8 (borrowAfter s base 0 (false))))) := by
    have eq : e.flags.cf = borrowAfter d base 32 d.flags.cf := h4.result
    rw [eq, i3, borrow_stable h3, borrow_stable h2, borrow_stable h1, borrow_stable h0]
  have site5 : e.rip + BitVec.ofNat 64 5 = base + BitVec.ofNat 64 151 := by
    rw [show e.rip = _ from h4.pc, BitVec.add_assoc]
    rfl
  have h5 : WordComparison e f base 40 151 e.flags.cf :=
    word_compare e base 40 151 5 true site5 (by decide) h4.live
  have i5 : f.flags.cf = borrowAfter s base 40 (borrowAfter s base 32 (borrowAfter s base 24 (borrowAfter s base 16 (borrowAfter s base 8 (borrowAfter s base 0 (false)))))) := by
    have eq : f.flags.cf = borrowAfter e base 40 e.flags.cf := h5.result
    rw [eq, i4, borrow_stable h4, borrow_stable h3, borrow_stable h2, borrow_stable h1, borrow_stable h0]
  constructor
  · rw [i5]
    simp only [borrowAfter, readLimbs, subLimbs, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
      Crypto.BlsFpSub.subWord_agrees]
  · exact (h5.memory).trans ((h4.memory).trans ((h3.memory).trans ((h2.memory).trans ((h1.memory).trans (h0.memory)))))
  · exact h5.pc
  · exact h5.live
  · intro r apart
    exact (h5.preserved r apart).trans ((h4.preserved r apart).trans ((h3.preserved r apart).trans ((h2.preserved r apart).trans ((h1.preserved r apart).trans (h0.preserved r apart)))))

theorem test_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 41#64) = true) :
    step test s = {s with rip := s.rip + (if s.flags.cf then 2#64 else 41#64)} := by
  cases carry : s.flags.cf <;> simp [test, step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, carry, Cpu.setRipChecked, target,
    Cpu.setRip, rejectOffset, testOffset, BitVec.add_assoc]

end Crypto.BlsFpFromBytes.StandardADXX86_64
