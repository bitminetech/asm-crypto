import Proofs.BlsMillerDouble.ARMSaved
import Proofs.BlsMiller.Original

set_option autoImplicit false
set_option maxRecDepth 20000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMiller (Space Extents Original)
open Crypto.ARM64.Imported (caller_outside_delta)

theorem Captured.original {s t : Arm64.State} (cap : Captured s t) (e : Extents (locations s) 864) :
    Original (locations s) s.mem t.mem := by
  have sp : Space (locations s) 864 := ⟨geometry s,e⟩
  apply sp.original
  intro p no
  have valid := (partition s).valid e
  have miss := mt ((partition s).inside e p) no
  rw [saves_exact] at valid miss
  have outside := caller_outside_delta _ valid p miss
  rw [cap.memory]
  apply Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 12 _
  exact Nat.le_trans (by decide : 8 * 12 ≤ 96) outside

#print axioms Captured.original

end Crypto.BlsMillerDouble.ARM64
