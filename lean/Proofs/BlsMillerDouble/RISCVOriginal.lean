import Proofs.BlsMillerDouble.RISCVSaved
import Proofs.BlsMiller.Original

set_option autoImplicit false
set_option maxRecDepth 20000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.BlsMiller (Space Extents Original)
open Crypto.ARM64.Imported (caller_outside_delta)

theorem Captured.original {s t : Crypto.RISCV64.CPU} (cap : Captured s t) (e : Extents (locations s) 816) :
    Original (locations s) s.mem t.mem := by
  have sp : Space (locations s) 816 := ⟨geometry s,e⟩
  apply sp.original
  intro p no
  have valid := (partition s).valid e
  have miss := mt ((partition s).inside e p) no
  rw [saves_exact] at valid miss
  have outside := caller_outside_delta _ valid p miss
  rw [cap.memory]
  apply Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 5 _
  exact Nat.le_trans (by decide : 8 * 5 ≤ 48) outside

#print axioms Captured.original

end Crypto.BlsMillerDouble.RISCV64
