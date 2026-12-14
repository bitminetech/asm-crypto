import Proofs.Secp256k1ModSub.RISCVEffects
import Proofs.Ed25519ScalarAdd.RISCVAccess

namespace Crypto.Secp256k1.ModSub.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_append linear_run_pc run_keeps_register)
open Crypto.Ed25519.ScalarAdd.RISCV64 (SameAddresses CallGrants Windows phaseChecked phase_grants phase_public
  finishCode execute)

private def arithmetic := difference ++ correction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem accesses :
    phaseChecked [10,11,12] [] arithmetic = true ∧ phaseChecked [] [13] finishCode = true := by
  decide +kernel

private theorem destination (s : CPU) : (execute arithmetic s).reg 13#5 = s.reg 13#5 := by
  have checked : arithmetic.all (fun op => decide (op.registerTarget ≠ some 13#5)) = true := by decide +kernel
  exact run_keeps_register arithmetic s _ (fun op p => of_decide_eq_true (List.all_eq_true.mp checked op p))

set_option maxRecDepth 8192 in
theorem public_trace {s t : CPU} (same : SameAddresses s t) : observations code s = observations code t := by
  have reads := phase_public accesses.1 (by decide +kernel) same.pc (by
    intro r h
    change r ∈ ([10,11,12] ++ [] : List Reg) at h
    simp at h
    rcases h with rfl | rfl | rfl
    exacts [same.left, same.right, same.modulus])
  have pc : (execute arithmetic s).pc = (execute arithmetic t).pc := by
    change (Crypto.AES128CTR.RISCV64.runDecoded arithmetic s).pc = (Crypto.AES128CTR.RISCV64.runDecoded arithmetic t).pc
    rw [linear_run_pc arithmetic s (by decide +kernel), linear_run_pc arithmetic t (by decide +kernel), same.pc]
  have stores := phase_public accesses.2 (by decide +kernel) pc (by
    intro r h
    change r ∈ ([] ++ [13] : List Reg) at h
    have eq : r = 13#5 := by simpa using h
    subst r
    rw [destination, destination, same.result])
  change observations (arithmetic ++ finishCode) s = observations (arithmetic ++ finishCode) t
  rw [observations_append, observations_append, reads]
  exact congrArg _ stores

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem call_grants {s : CPU} (g : CallGrants s) : DataGrants code s := by
  have input : Windows [10,11,12] [] s := by
    refine ⟨?_, by simp⟩
    intro r member
    simp at member
    rcases member with rfl | rfl | rfl
    exacts [g.left, g.right, g.modulus]
  have output : Windows [] [13] (execute arithmetic s) := by
    refine ⟨by simp, ?_⟩
    intro r h off aligned fit
    have eq : r = 13#5 := by simpa using h
    subst r
    obtain ⟨_, flag, before, _, _, _, _⟩ := difference_effect s
    obtain ⟨_, after, _, _, _⟩ := correction_effect (execute difference s) _ flag
    have memory : (execute arithmetic s).mem = s.mem := by
      simpa only [execute, arithmetic, List.foldl_append] using after.trans before
    rw [destination, memory]
    exact g.result off aligned fit
  change DataGrants (arithmetic ++ finishCode) s
  rw [Crypto.AES128CTR.RISCV64.data_grants_append]
  exact ⟨phase_grants input accesses.1, phase_grants output accesses.2⟩

end Crypto.Secp256k1.ModSub.RISCV64
