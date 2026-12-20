import Proofs.BlsFastAggregateVerifyCached.RISCVComparePath
import Proofs.BlsKeyCacheFill.Comparison

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.BlsKeyCacheFill (Word compareAt difference)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {s t : CPU}
theorem compareStart_public (pc : s.pc = t.pc) :
    observations compareStart s = observations compareStart t := by
  unfold compareStart
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,pc]

theorem compareWord_public (pc : s.pc = t.pc) (a29 : s.reg 29#5 = t.reg 29#5) (a30 : s.reg 30#5 = t.reg 30#5) :
    observations compareWord s = observations compareWord t := by
  unfold compareWord body back
  have r29 : s.regs[29] = t.regs[29] := a29
  have r30 : s.regs[30] = t.regs[30] := a30
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,r29,r30,pc]

theorem compareEnd_public (pc : s.pc = t.pc) :
    observations compareEnd s = observations compareEnd t := by
  unfold compareEnd
  simp (config := {decide := true}) [
    observations,Op.accesses,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,pc]

theorem comparison_public (pc : s.pc = t.pc) (entry : s.reg 26#5 = t.reg 26#5)
    (key : s.reg 25#5 = t.reg 25#5) (n : Nat) (bound : n ≤ 6) :
    comparisonEvents s n = comparisonEvents t n := by
  induction n with
  | zero => exact compareStart_public pc
  | succ n ih =>
    obtain ⟨_,l⟩ := comparison_effect s n (by omega)
    obtain ⟨_,k⟩ := comparison_effect t n (by omega)
    rw [comparisonEvents,comparisonEvents,ih (by omega),compareWord_public (s := comparisonPrefix s n)
      (t := comparisonPrefix t n) (by rw [l.atPC,k.atPC,pc]) (by rw [l.lhs,k.lhs,entry])
      (by rw [l.rhs,k.rhs,key])]

theorem compare_public (pc : s.pc = t.pc) (entry : s.reg 26#5 = t.reg 26#5)
    (key : s.reg 25#5 = t.reg 25#5) : compareTrace s = compareTrace t := by
  rw [compareTrace,compareTrace,comparison_public pc entry key 6 le_rfl,
    compareEnd_public (s := comparison s) (t := comparison t) (by rw [(compare_all s).atPC,(compare_all t).atPC,pc])]


theorem comparison_length (s : CPU) (n : Nat) : (comparisonEvents s n).length = 4 + 8*n := by
  induction n with
  | zero => rw [comparisonEvents,observations_length];rfl
  | succ n ih =>
    rw [comparisonEvents,List.length_append,ih,observations_length,Nat.mul_succ,← Nat.add_assoc]
    rfl

theorem compare_length (s : CPU) : (compareTrace s).length = 53 := by
  rw [compareTrace,List.length_append,comparison_length,observations_length]
  rfl

#print axioms compareStart_public
#print axioms compareWord_public
#print axioms compareEnd_public
#print axioms comparison_public
#print axioms compare_public
#print axioms comparison_length
#print axioms compare_length

end Crypto.BlsFastAggregateVerifyCached.RISCV64
