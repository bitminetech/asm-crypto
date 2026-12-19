import Proofs.KzgTrustedSetupOfBytes.RISCVPrologue
import Proofs.KzgTrustedSetupOfBytes.RISCVGate
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute lift_execute)

open Crypto.KzgTrustedSetupOfBytes.Image

theorem data_from_rows (s : CPU) (ops : List Op)
    (access : ∀ row ∈ observations ops s, ∀ a ∈ row.drop 1, a.permitted s.mem = true) :
    DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    exact ⟨List.all_eq_true.mpr (access _ List.mem_cons_self),
      ih _ (fun row h a hit => op.permitted_after s a (access row (List.mem_cons_of_mem _ h) a hit))⟩

theorem first_checked : checkFragment 36 (firstOps.map Op.core) = true := by
  decide +kernel

theorem first_grants {s : CPU} (h : (Access.read (s.reg 9+16) .double).permitted s.mem = true) : DataGrants (firstOps.map Op.core) s := by
  apply data_from_rows
  have trace : observations (firstOps.map Op.core) s = firstLog s := by
    rw [← first_events]
    rfl
  intro row here a hit
  rw [trace] at here
  simp only [firstLog,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  exact h

theorem first_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 36#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (data : DataGrants (firstOps.map Op.core) s) :
    Replay base s (firstLog s) (firstTest s) := by
  have path := fragment_replay first_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (firstOps.map Op.core) s = firstTest s := by
    change execute (firstOps.map Op.core) s = _
    rw [lift_execute,first_effect]
  have trace : observations (firstOps.map Op.core) s = firstLog s := by
    rw [← first_events]
    rfl
  rw [exec,trace] at path
  exact path

theorem middle_checked : checkFragment 48 (middleOps.map Op.core) = true := by
  decide +kernel

theorem middle_grants {s : CPU} (h : (Access.read (s.reg 18+16) .double).permitted s.mem = true) : DataGrants (middleOps.map Op.core) s := by
  apply data_from_rows
  have trace : observations (middleOps.map Op.core) s = middleLog s := by
    rw [← middle_events]
    rfl
  intro row here a hit
  rw [trace] at here
  simp only [middleLog,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  exact h

theorem middle_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 48#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (data : DataGrants (middleOps.map Op.core) s) :
    Replay base s (middleLog s) (middleTest s) := by
  have path := fragment_replay middle_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (middleOps.map Op.core) s = middleTest s := by
    change execute (middleOps.map Op.core) s = _
    rw [lift_execute,middle_effect]
  have trace : observations (middleOps.map Op.core) s = middleLog s := by
    rw [← middle_events]
    rfl
  rw [exec,trace] at path
  exact path

theorem last_checked : checkFragment 56 (lastOps.map Op.core) = true := by
  decide +kernel

theorem last_grants {s : CPU} (h : (Access.read (s.reg 19+16) .double).permitted s.mem = true) : DataGrants (lastOps.map Op.core) s := by
  apply data_from_rows
  have trace : observations (lastOps.map Op.core) s = lastLog s := by
    rw [← last_events]
    rfl
  intro row here a hit
  rw [trace] at here
  simp only [lastLog,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl | rfl <;>
    simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton,List.not_mem_nil] at hit
  all_goals subst a
  exact h

theorem last_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 56#64) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (data : DataGrants (lastOps.map Op.core) s) :
    Replay base s (lastLog s) (lastTest s) := by
  have path := fragment_replay last_checked pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded (lastOps.map Op.core) s = lastTest s := by
    change execute (lastOps.map Op.core) s = _
    rw [lift_execute,last_effect]
  have trace : observations (lastOps.map Op.core) s = lastLog s := by
    rw [← last_events]
    rfl
  rw [exec,trace] at path
  exact path

#print axioms data_from_rows
#print axioms first_checked
#print axioms first_grants
#print axioms first_linked
#print axioms middle_checked
#print axioms middle_grants
#print axioms middle_linked
#print axioms last_checked
#print axioms last_grants
#print axioms last_linked

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper
