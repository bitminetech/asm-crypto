import Proofs.KzgVerifyKzgProof.Layout
import Proofs.KzgFrFromDigest.Encoding
import Proofs.KzgVerifyImpl.Keep

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)

structure Contents (l : Layout) (v : Input) (m : Arm64.Memory) : Prop where
  origin : ∃ raw, TrustedSetupOfBytes.reference raw = .ok v.setup
  settings : TrustedSetupOfBytes.Settings l.settings m v.setup
  commitment : (readWords m l.commitment).bytes = v.commitment
  z : digestAt m l.z = v.z
  y : digestAt m l.y = v.y
  proof : (readWords m l.proof).bytes = v.proof
  size : m.read64 l.work = BitVec.ofNat 64 v.capacity

/-- Exactly the public inputs needed after reading the scratch header. -/
structure Data (l : Layout) (v : Input) (m : Arm64.Memory) : Prop where
  setup : BlsG2Mul.Holds m l.worker.setup (setupPoint v.setup)
  curve : BlsG2Double.onCurve (setupPoint v.setup)
  commitment : (readWords m l.commitment).bytes = v.commitment
  z : digestAt m l.z = v.z
  y : digestAt m l.y = v.y
  proof : (readWords m l.proof).bytes = v.proof

variable {l : Layout} {v : Input} {m n : Arm64.Memory} {p : Address}

theorem Contents.data (c : Contents l v m) : Data l v m :=
  ⟨setup_loaded c.settings,c.origin.elim fun _ ok => setup_curve ok,c.commitment,c.z,c.y,c.proof⟩

theorem digest_keep (valid : (⟨p,32⟩ : Region).Valid) (h : Unchanged m n ⟨p,32⟩) :
    digestAt n p = digestAt m p := by
  have same : AES128GHASH.RV64.octets n p 32 = AES128GHASH.RV64.octets m p 32 := by
    unfold AES128GHASH.RV64.octets
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (h _ (caller_region_contains_offset _ valid i (List.mem_range.mp hi))))
  simp only [digestAt,same]

theorem Valid.setup_valid (h : Valid l v) : l.worker.key.Valid :=
  Crypto.HMACSHA256.regionSlice_valid l.setup 1179936 288 (h.input .settings)
    (by decide +kernel : 1179936 + 288 ≤ 1198368)

theorem Data.keep (c : Data l v m) (valid : Valid l v)
    (same : ∀ i, Unchanged m n (l.source i)) : Data l v n := by
  refine ⟨c.setup.preserve valid.setup_valid ((same .settings).sub valid.key_in),c.curve,?_,?_,?_,?_⟩
  · rw [BlsFp12Conjugate.words_agree n m (base := l.commitment) (valid.input .commitment) (same .commitment)]
    exact c.commitment
  · exact (digest_keep (p := l.z) (valid.input .z) (same .z)).trans c.z
  · exact (digest_keep (p := l.y) (valid.input .y) (same .y)).trans c.y
  · rw [BlsFp12Conjugate.words_agree n m (base := l.proof) (valid.input .proof) (same .proof)]
    exact c.proof

#print axioms Contents.data
#print axioms digest_keep
#print axioms Valid.setup_valid
#print axioms Data.keep

end Crypto.Kzg.VerifyKzgProof
