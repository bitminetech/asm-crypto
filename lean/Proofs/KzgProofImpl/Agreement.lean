import Proofs.KzgProofImpl.Headers
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace Crypto.Kzg.ProofImpl
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Scratch slot residue words words_same)
open Crypto.Kzg.QuotientInDomain (Holds)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {r : Request} {f g : Stack} {m n k u : Arm64.Memory} {p : Address} {i : Nat}


theorem Still.root (h : Still r m n) (l : Layout r f) (hi : i < 4096) :
    residue n (r.hit i).z = residue m (r.hit i).z := by
  apply BatchInverse.scalar_same (l.valid.hit hi).z rfl
  intro p hp
  exact h p (.inr (.inl (l.valid.roots_inside p (slot_part hi l.valid.roots rfl p hp))))

theorem Still.args (h : Still r m n) (l : Layout r f)
    (hi : i < 4096) (c : (r.hit i).Canonical m) :
    (r.hit i).Canonical n ∧ (r.hit i).answer n = (r.hit i).answer m := by
  have point := h.root l hi
  have stable := h.stable
  have val : residue n (r.hit i).y = residue m (r.hit i).y := stable.value.residue_eq l.valid.value rfl
  have inp : (r.hit i).inputs n = (r.hit i).inputs m := stable.shared.inputs l.valid
  refine ⟨⟨point.symm ▸ c.z,val.symm ▸ c.y,?_⟩,?_⟩
  · rw [inp];exact c.poly
  · rw [QuotientInDomain.Request.answer,point,inp,val];rfl


theorem Still.eval (h : Still r m n) (ok : r.Valid) :
    r.eval.answer n = r.eval.answer m := by
  have e := h.stable.shared.eval ok
  rw [Evaluate.Request.answer,e.1,e.2];rfl

end Crypto.Kzg.ProofImpl
