import Proofs.KzgCosetFft.Semantics

set_option autoImplicit false
namespace Crypto.Kzg.CosetFft
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.Fft (Request Canonical)

def SameData (r : Request) (m n : Arm64.Memory) :=
  ∀ p, r.writable p → n.cells p = m.cells p

def Change (r : Request) (sh : Bool) (m n : Arm64.Memory) :=
  if sh then Shifted r m n else words r.state n 0 r.n = r.answer m

variable {r : Request} {m n u t v w : Arm64.Memory} {sh : Bool}

theorem Change.canonical (h : Change r sh m n) : Canonical r.state n r.n := by
  unfold Change at h
  split at h
  · exact Shifted.canonical h
  · exact fft_canonical h

theorem SameData.inputs (h : SameData r n u) (valid : r.Valid) (inputs : r.Inputs m)
    (ok : Canonical r.state n r.n) (same : ∀ p, r.shared p → u.cells p = m.cells p) :
    r.Inputs u := by
  refine transfer_inputs valid inputs (canonical_of_words ?_) same
  rw [data_kept valid h,Fft.read_encoded ok.rep,Fft.encoded]
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact FrInverse.encoded_canonical y

theorem SameData.trans (h : SameData r n u) (g : SameData r u v) : SameData r n v :=
  fun p hp => (g p hp).trans (h p hp)

theorem composed (ok : r.Valid) (first : SameData r m u) (left : Change r (!r.inverse) u t)
    (between : SameData r t v) (right : Change r r.inverse v w) (last : SameData r w n)
    (start : ∀ p, r.shared p → u.cells p = m.cells p)
    (middle : ∀ p, r.shared p → v.cells p = m.cells p) :
    words r.state n 0 r.n = answer r m := by
  rw [data_kept ok last]
  cases dir : r.inverse
  · rw [dir] at left right
    exact combine_forward ok dir first left middle between right
  · rw [dir] at left right
    exact combine_inverse ok dir first start left between right

end Crypto.Kzg.CosetFft
