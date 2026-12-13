import Proofs.Ed25519Verify.ARM64RootData

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PointEncode (coordinate)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)

theorem pointAt_coordinate (s : State) (p : BitVec 64) (j : Fin 4) :
    coordinate (pointAt s p) j = fieldAt s (p + BitVec.ofNat 64 (j.val * 32)) := by
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  rw [show (fieldAt s (p + BitVec.ofNat 64 (j.val * 32)))[i].toBitVec = _ from field_byte _ _ ⟨i, hi⟩]
  simp only [coordinate, pointAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec,
    BitVec.add_assoc, BitVec.ofNat_add]

theorem pointAt_of_coordinates {s t : State} {p q : BitVec 64}
    (same : ∀ j : Fin 4,
      fieldAt s (p + BitVec.ofNat 64 (j.val * 32)) = fieldAt t (q + BitVec.ofNat 64 (j.val * 32))) :
    pointAt s p = pointAt t q := by
  apply Vector.ext
  intro i hi
  let coord : Fin 4 := ⟨i / 32, by omega⟩
  have byte : i % 32 < 32 := Nat.mod_lt _ (by decide)
  have offset : coord.val * 32 + i % 32 = i := by dsimp [coord]; omega
  have v := congrArg (fun a : Vector UInt8 32 => a[i % 32]) (same coord)
  rw [← pointAt_coordinate, ← pointAt_coordinate] at v
  simp only [coordinate, Vector.getElem_ofFn] at v
  simpa only [offset] using v

theorem pointAt_sameCells {p : BitVec 64} {s t : State}
    (valid : (⟨p, 128⟩ : Region).Valid)
    (same : ∀ a, (⟨p, 128⟩ : Region).Contains a → s.mem.cells a = t.mem.cells a) :
    pointAt s p = pointAt t p := by
  apply Vector.ext
  intro i hi
  simp only [pointAt, Vector.getElem_ofFn]
  have hit := caller_region_contains_offset (⟨p, 128⟩ : Region) valid i hi
  unfold Memory.read8
  rw [same _ hit]

end Crypto.Ed25519.Verify.ARM64
