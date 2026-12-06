import Proofs.BlsG2Add.RISCVFillPoint
import Proofs.BlsG2Add.RISCVProjection

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2Double.RISCV64 (loop loopEvents)
open Crypto.AES128CTR.RISCV64 (DataGrants FixedOperands DataOperand)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (execute)

theorem zero_grants (s : CPU) (write : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants (aesOps zeroCycle) s := by
  let head := zeroCycle.take 1
  let tail := zeroCycle.drop 1
  have stores : DataGrants (aesOps head) s := by
    apply DataGrants.of_fixed_operands _ _ [30#5] (FixedOperands.of_check (by decide +kernel))
    intro op found a operand
    have listed := List.mem_filterMap.mpr ⟨op,found,operand⟩
    change a ∈ [⟨true,30#5,0#64,.double⟩] at listed
    obtain rfl := List.mem_singleton.mp listed
    simpa [DataOperand.access] using write
  rw [show zeroCycle = head ++ tail from rfl,aesOps,List.map_append]
  exact (Crypto.AES128CTR.RISCV64.data_grants_append _ _ _).mpr ⟨stores,DataGrants.no_memory _ _ rfl⟩

theorem copy_grants (s : CPU)
    (read : (Access.read (s.reg 14#5) .double).permitted s.mem = true)
    (write : (Access.write (s.reg 15#5) .double).permitted s.mem = true)
    (other : (Access.write (s.reg 15#5+96#64) .double).permitted s.mem = true) :
    DataGrants (aesOps oneCycle) s := by
  let head := oneCycle.take 3
  let tail := oneCycle.drop 3
  have loads : DataGrants (aesOps head) s := by
    apply DataGrants.of_fixed_operands _ _ [14#5,15#5] (FixedOperands.of_check (by decide +kernel))
    intro op found a operand
    have listed := List.mem_filterMap.mpr ⟨op,found,operand⟩
    change a ∈ [⟨false,14#5,0#64,.double⟩,⟨true,15#5,0#64,.double⟩,⟨true,15#5,96#64,.double⟩] at listed
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
    rcases listed with rfl | rfl | rfl
    · simpa [DataOperand.access] using read
    · simpa [DataOperand.access] using write
    · simpa [DataOperand.access] using other
  rw [show oneCycle = head ++ tail from rfl,aesOps,List.map_append]
  exact (Crypto.AES128CTR.RISCV64.data_grants_append _ _ _).mpr ⟨loads,DataGrants.no_memory _ _ rfl⟩

theorem zero_path {initial s : CPU} {off : Nat} (placed : Placed initial s)
    (pc : s.pc = initial.pc+BitVec.ofNat 64 off)
    (cert : checkFragment riscvInstructions off (aesOps zeroCycle) = true)
    (count : s.reg 7#5 = 36#64) (write : ∀ i : Fin 36,
      (Access.write (s.reg 30#5+BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true)
    (n : Nat) (fits : n ≤ 36) :
    Path initial s (loopEvents zeroCycle s n) (loop zeroCycle n s) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have old := ih (by omega)
    have done := zero_loop s count n (by omega)
    have here : (loop zeroCycle n s).pc = initial.pc+BitVec.ofNat 64 off := by rw [done.pc,if_neg (by omega : n ≠ 36),pc]
    have reach := fragment_path (old.keeps_placed placed) here cert (zero_grants _ (by
      rw [done.pointer]
      exact old.keeps_grant _ (write ⟨n,by omega⟩)))
    exact old.append reach

theorem copy_path {initial s : CPU} {off : Nat} (placed : Placed initial s)
    (pc : s.pc = initial.pc+BitVec.ofNat 64 off)
    (cert : checkFragment riscvInstructions off (aesOps oneCycle) = true)
    (count : s.reg 12#5 = 6#64)
    (unchanged : ∀ i < 6, (pairStores s.mem (s.reg 15#5) (constantsWords s) i).read64
      (s.reg 14#5+BitVec.ofNat 64 (8 * i)) = constantsWords s i)
    (read : ∀ i : Fin 6, (Access.read (s.reg 14#5+BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true)
    (write : ∀ i : Fin 6, (Access.write (s.reg 15#5+BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true)
    (other : ∀ i : Fin 6, (Access.write (s.reg 15#5+BitVec.ofNat 64 (8 * i.val)+96#64) .double).permitted s.mem = true)
    (n : Nat) (fits : n ≤ 6) :
    Path initial s (loopEvents oneCycle s n) (loop oneCycle n s) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have old := ih (by omega)
    have done := copy_loop s count unchanged n (by omega)
    have here : (loop oneCycle n s).pc = initial.pc+BitVec.ofNat 64 off := by rw [done.pc,if_neg (by omega : n ≠ 6),pc]
    have reach := fragment_path (old.keeps_placed placed) here cert (copy_grants _
      (by rw [done.inPtr]; exact old.keeps_grant _ (read ⟨n,by omega⟩))
      (by rw [done.outPtr]; exact old.keeps_grant _ (write ⟨n,by omega⟩))
      (by rw [done.outPtr]; exact old.keeps_grant _ (other ⟨n,by omega⟩)))
    exact old.append reach

end Crypto.BlsG2Add.RISCV64
