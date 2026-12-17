import Proofs.KzgG1Fft.Results

set_option autoImplicit false
namespace Crypto.Kzg.G1Fft
open Crypto.BlsG1Double (readPoint)

theorem Request.Result.transport {r : Request} {m s t : Arm64.Memory}
    (v : r.Valid) (h : r.Result m s)
    (agrees : ∀ p, r.state.Contains p → t.cells p = s.cells p) : r.Result m t := by
  have eq (i : Nat) (hi : i < r.n) :
      readPoint t (pointSlot r.state i).base = readPoint s (pointSlot r.state i).base :=
    same_point (a := pointSlot r.state i)
      (Crypto.HMACSHA256.regionSlice_valid _ _ _ v.state (by change 144*i+144 ≤ 144*r.n;omega))
      rfl (fun p hit => agrees p (v.dataSlot hi p hit))
  refine ⟨fun i hi => ?_,h.2.1,?_⟩
  · rw [eq i hi]
    exact h.1 i hi
  · intro i
    have e : cells r.state t i.val = cells r.state s i.val := by
      unfold cells
      rw [eq _ i.isLt]
    rw [e]
    exact h.2.2 i

#print axioms Request.Result.transport
end Crypto.Kzg.G1Fft
