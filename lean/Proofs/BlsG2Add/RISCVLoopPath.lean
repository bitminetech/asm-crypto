import Proofs.BlsG2Add.RISCVSelectCode
import Proofs.BlsG2Double.RISCVLoopPath
import Proofs.AES128CTR.RISCV64PublicFragment

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (Op DataGrants run_core observations FixedOperands DataOperand)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsG2Double.RISCV64 (loop loopEvents)
open Crypto.Poly1305.RISCV64 (execute)

theorem fragment_path {initial s : CPU} {off : Nat} {ops : List Crypto.Poly1305.RISCV64.Op}
    (placed : Placed initial s) (pc : s.pc = initial.pc + BitVec.ofNat 64 off)
    (checked : checkFragment riscvInstructions off (aesOps ops) = true) (grants : DataGrants (aesOps ops) s) :
    Path initial s (observations (aesOps ops) s) (execute ops s) := by
  have linked := Path.one placed Image.wrapper checked pc grants
  rwa [show Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) s = execute ops s from run_core _ _] at linked

theorem loop_path {initial start : CPU} {off : Nat} {ops : List Crypto.Poly1305.RISCV64.Op}
    (placed : Placed initial start) (checked : checkFragment riscvInstructions off (aesOps ops) = true)
    (n : Nat) (pc : ∀ i < n, (loop ops i start).pc = initial.pc+BitVec.ofNat 64 off)
    (grants : ∀ i < n, DataGrants (aesOps ops) (loop ops i start)) :
    Path initial start (loopEvents ops start n) (loop ops n start) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have earlier := ih (fun i h => pc i (by omega)) (fun i h => grants i (by omega))
    exact earlier.append (fragment_path (earlier.keeps_placed placed) (pc n (by omega)) checked (grants n (by omega)))

theorem compare_grants (s : CPU) (left : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (right : (Access.read (s.reg 30#5) .double).permitted s.mem = true) : DataGrants (aesOps compareCycle) s := by
  let body := compareCycle.take 4
  let tail := compareCycle.drop 4
  have head : DataGrants (aesOps body) s := by
    apply DataGrants.of_fixed_operands _ _ [29#5,30#5] (FixedOperands.of_check (by decide +kernel))
    intro op present a found
    have asks := List.mem_filterMap.mpr ⟨op,present,found⟩
    change a ∈ [⟨false,29#5,0#64,.double⟩,⟨false,30#5,0#64,.double⟩] at asks
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at asks
    rcases asks with rfl | rfl
    · simpa [DataOperand.access] using left
    · simpa [DataOperand.access] using right
  rw [show compareCycle = body ++ tail from rfl,aesOps,List.map_append]
  exact (Crypto.AES128CTR.RISCV64.data_grants_append _ _ _).mpr ⟨head,DataGrants.no_memory _ _ rfl⟩

theorem select_grants (s : CPU) (inputs : ∀ r ∈ [24#5,29#5,28#5,9#5,18#5],
      (Access.read (s.reg r) .double).permitted s.mem = true)
    (output : (Access.write (s.reg 19#5) .double).permitted s.mem = true) : DataGrants (aesOps selectCycle) s := by
  let body := selectCycle.take 18
  let tail := selectCycle.drop 18
  have head : DataGrants (aesOps body) s := by
    apply DataGrants.of_fixed_operands _ _ [24#5,29#5,28#5,9#5,18#5,19#5] (FixedOperands.of_check (by decide +kernel))
    intro op present a found
    have asks := List.mem_filterMap.mpr ⟨op,present,found⟩
    change a ∈ [⟨false,24#5,0#64,.double⟩,⟨false,29#5,0#64,.double⟩,⟨false,28#5,0#64,.double⟩,
      ⟨false,9#5,0#64,.double⟩,⟨false,18#5,0#64,.double⟩,⟨true,19#5,0#64,.double⟩] at asks
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at asks
    rcases asks with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [DataOperand.access] using inputs 24#5 (by decide)
    · simpa [DataOperand.access] using inputs 29#5 (by decide)
    · simpa [DataOperand.access] using inputs 28#5 (by decide)
    · simpa [DataOperand.access] using inputs 9#5 (by decide)
    · simpa [DataOperand.access] using inputs 18#5 (by decide)
    · simpa [DataOperand.access] using output
  rw [show selectCycle = body ++ tail from rfl,aesOps,List.map_append]
  exact (Crypto.AES128CTR.RISCV64.data_grants_append _ _ _).mpr ⟨head,DataGrants.no_memory _ _ rfl⟩

end Crypto.BlsG2Add.RISCV64
