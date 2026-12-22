import Proofs.Secp256k1Sign.MacLayout

namespace Crypto.Secp256k1.Sign
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (write64_cells_outside)
open Arm64 (Memory)

set_option maxHeartbeats 2800000

theorem MacFrame.push {m sp c} (h : MacFrame m sp c) (v : c.Valid)
    (hi : sp.toNat + 424 ≤ 2^64) (link : BitVec 64) :
    MacFrame (m.write64 (sp - 8#64) link) sp c := by
  refine ⟨h.key.preserved v.1 (extent := 56) (by simp [Mac.key]) ?_ ?_,
    h.message.preserved v.2.1 (extent := 128) (by simp [Mac.message]) ?_ ?_,?_⟩
  · simp only [Region.Valid]
    omega
  · intro p hp
    simp only [Region.Contains] at hp
    apply write64_cells_outside
    bv_omega
  · simp only [Region.Valid]
    bv_omega
  · intro p hp
    simp only [Region.Contains] at hp
    apply write64_cells_outside
    bv_omega
  · rw [← h.capacity]
    apply read64_eq_of_cells
    intro i
    apply write64_cells_outside
    have := i.isLt
    bv_omega

theorem MacOutput.unpush {m n : Memory} {sp link c}
    (h : MacOutput (m.write64 (sp - 8#64) link) n sp c) (lo : 896 ≤ sp.toNat) :
    MacOutput m n sp c := by
  refine ⟨h.tag,?_⟩
  intro p hp
  rw [h.kept p hp]
  apply write64_cells_outside
  unfold MacUntouched at hp
  bv_omega

end Crypto.Secp256k1.Sign
