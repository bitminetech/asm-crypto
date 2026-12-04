import Proofs.ModularSub.RISCVEffects
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.P256.ModSub.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open Crypto.P256.ModAdd.RISCV64 (CallGrants Windows phaseChecked phase_grants publicPath phase_public SameAddresses)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem operands_checked : phaseChecked [11, 12, 13] [10] code = true := by decide +kernel

theorem public_trace {s t : CPU} (same : SameAddresses s t) : observations code s = observations code t := by
  refine phase_public operands_checked (by decide +kernel) same.pc ?_
  intro r member
  change r ∈ ([11, 12, 13] ++ [10] : List Crypto.RISCV64.Reg) at member
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  exacts [same.left, same.right, same.modulus, same.result]

theorem call_grants {s : CPU} (grants : CallGrants s) : DataGrants code s := by
  refine phase_grants (read := [11, 12, 13]) (write := [10]) ⟨?_, ?_⟩ operands_checked
  · intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    exacts [grants.left, grants.right, grants.modulus]
  · intro r member
    have eq : r = 10#5 := by simpa using member
    subst r
    exact grants.result

end Crypto.P256.ModSub.RISCV64
