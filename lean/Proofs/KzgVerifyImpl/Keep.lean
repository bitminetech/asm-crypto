import Proofs.KzgVerifyImpl.Frame
import Proofs.KzgVerifyImpl.Decision

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open EthLib.Cryptography.Bls (G1 G2 Fp Fr)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsHashToG2Point (Retained)

variable {l : Layout} {k : Stack} {m n : Arm64.Memory} {a : Input} {b d : Slot}
  {g : G1 Fp} {q : G2} {x : Fr} {p : Word}

def Slot.mutable : Slot → Prop
  | .commitment | .proof | .z | .y => False
  | _ => True

theorem ScalarAt.keep (h : ScalarAt m p x) (v : (⟨p,32⟩ : Region).Valid)
    (same : Unchanged m n ⟨p,32⟩) : ScalarAt n p x := by
  have f := field_kept v same
  exact ⟨f.symm ▸ h.canonical,by rw [f,h.decoded]⟩

theorem Update.unchanged (u : Update l k d m n) (ne : d ≠ b) :
    Unchanged m n ⟨l.ptr b,b.width⟩ := by
  rw [← l.at_slot b]
  exact u.keeps b ne

theorem Update.preserved (u : Update l k d m n) (v : l.Valid) (b : Slot) (ne : d ≠ b)
    (w : Nat) (fit : w ≤ b.width) : (⟨l.ptr b,w⟩ : Region).Valid ∧ Unchanged m n ⟨l.ptr b,w⟩ := by
  have bound : 0 + w ≤ (⟨l.ptr b,b.width⟩ : Region).bytes := by simpa using fit
  have e : regionSlice ⟨l.ptr b,b.width⟩ 0 w = ⟨l.ptr b,w⟩ := by simp [regionSlice]
  rw [← e]
  exact ⟨regionSlice_valid _ _ _ (v.extent b) bound,
    (u.unchanged ne).sub (regionSlice_inside _ _ _ (v.extent b) bound)⟩

theorem Update.g1 (u : Update l k d m n) (v : l.Valid) (b : Slot) (ne : d ≠ b)
    (fit : 144 ≤ b.width) (h : Holds m (l.ptr b) g) : Holds n (l.ptr b) g :=
  let f := u.preserved v b ne 144 fit
  h.preserve f.1 f.2

theorem Update.g2 (u : Update l k d m n) (v : l.Valid) (b : Slot) (ne : d ≠ b)
    (fit : 288 ≤ b.width) (h : BlsG2Mul.Holds m (l.ptr b) q) : BlsG2Mul.Holds n (l.ptr b) q :=
  let f := u.preserved v b ne 288 fit
  h.preserve f.1 f.2

theorem Update.number (u : Update l k d m n) (v : l.Valid) (ne : d ≠ .scalar) :
    (readLimbs n l.scalar).value = (readLimbs m l.scalar).value := by
  have h : field n l.scalar = field m l.scalar := field_kept (v.extent .scalar) (u.unchanged ne)
  rw [← field_value,h,field_value]

theorem Update.operands (u : Update l k d m n) (v : Space l k) (w : d.mutable)
    (h : Operands l m a) : Operands l n a := by
  have disj {b : Slot} (r : ¬b.mutable) : d ≠ b := fun e => r (e ▸ w)
  exact ⟨h.setup.preserve v.layout.key (u.toEffect.setup v),
    u.g1 v.layout .commitment (disj id) (by decide) h.commitment,
    u.g1 v.layout .proof (disj id) (by decide) h.proof,
    h.z.keep (v.layout.extent .z) (u.unchanged (b := .z) (disj id)),
    h.y.keep (v.layout.extent .y) (u.unchanged (b := .y) (disj id)),
    h.setupCurve,h.commitmentCurve,h.proofCurve⟩

#print axioms ScalarAt.keep
#print axioms Update.unchanged
#print axioms Update.preserved
#print axioms Update.g1
#print axioms Update.g2
#print axioms Update.number
#print axioms Update.operands

end Crypto.Kzg.VerifyImpl
