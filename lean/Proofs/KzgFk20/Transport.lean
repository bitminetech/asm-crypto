import Proofs.KzgFk20.Stable
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.Fk20

open EthLib.Cryptography.Kzg (TrustedSetup)
variable {r : Request} {st : TrustedSetup} {m n t : Arm64.Memory}

theorem Request.Result.transfer (h : r.Result st m n) (v : r.Valid)
    (same : ∀ p, r.writable p → t.cells p = n.cells p) :
    r.Result st m t := by
  have cells := move_output (b := r) (m := n) (n := t) v.output
    (fun p hp => same p (.inr (.inl hp)))
  have ps : readProofs r.out t = readProofs r.out n := by
    unfold readProofs
    apply congrArg Array.ofFn
    funext i
    have hi : i.val < 128 := i.isLt
    exact move_proof v hi (fun p hp => same p (.inr (.inr (v.proof_inside hi p hp))))
  rw [Request.Result,cells,ps]
  exact h

#print axioms Request.Result.transfer
end Crypto.Kzg.Fk20
