import Proofs.KzgG1Lincomb.Request

set_option autoImplicit false
namespace Crypto.Kzg.G1Lincomb
open Crypto.Kzg.G1Fft (same_point)

theorem Request.Result.transport {r : Request} {m s t : Arm64.Memory} {code : BitVec 64}
    (v : r.Valid) (h : r.Result m s code)
    (agrees : ∀ p, r.out.Contains p → t.cells p = s.cells p) : r.Result m t code := by
  refine ⟨h.1,?_,h.2.2⟩
  intro success
  obtain ⟨x,e,p⟩ := h.2.1 success
  have eq := same_point v.output rfl agrees
  refine ⟨x,e,?_,?_,p.curve⟩
  · rw [eq];exact p.canonical
  · rw [eq];exact p.value

#print axioms Request.Result.transport
end Crypto.Kzg.G1Lincomb
