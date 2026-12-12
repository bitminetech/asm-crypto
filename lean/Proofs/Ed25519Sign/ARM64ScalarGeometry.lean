import Proofs.Ed25519Sign.ARM64ScalarArguments
import Proofs.Ed25519Sign.ARM64Reduce
import Proofs.Ed25519ScalarReduce.ARMConstants

namespace Crypto.Ed25519.Sign.ARM64.Scalar

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.ScalarReduce (modulusWords)
open Crypto.Ed25519.ScalarReduce.ARM64 (modulusLimbs order_words radix_squared_words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice stackRegion_valid regionSlice_valid
  regionSlice_inside regionSlices_disjoint)

def textArea (slot : Slot) (base : Word) : Region :=
  ⟨slot.childBase base, match slot with | .add => 96 | _ => 896⟩

theorem poolRegion_eq (base : Word) :
    Crypto.Ed25519.ScalarReduce.ARM64.poolRegion (Reduce.childBase base) = modulusArea base := by
  change (⟨base + 1040#64 + 4872#64, 136⟩ : Region) = ⟨base + 5912#64, 136⟩
  rw [BitVec.add_assoc]
  rfl

open Crypto.Ed25519.ScalarReduce.ARM64 (Text) in
theorem textRegion_eq (base : Word) (t : Text) (separate : t ≠ .entry) :
    t.region (Reduce.childBase base) = textArea (match t with | .addition => .add | _ => .multiply) base := by
  cases t with
  | entry => exact (separate rfl).elim
  | multiply =>
    change (⟨base + 1040#64 + 240#64, 896⟩ : Region) = ⟨base + 1280#64, 896⟩
    rw [BitVec.add_assoc]
    rfl
  | addition =>
    change (⟨base + 1040#64 + 1136#64, 96⟩ : Region) = ⟨base + 2176#64, 96⟩
    rw [BitVec.add_assoc]
    rfl

structure Destination (root base signature : Word) (m : Arm64.Memory) : Prop where
  valid : (⟨signature, 64⟩ : Region).Valid
  aligned : signature.toNat % 8 = 0
  write : ∀ p, (⟨signature, 64⟩ : Region).Contains p → m.canWrite p 1 = true
  frame : (⟨signature, 64⟩ : Region).Disjoint (localFrame root)
  pool : (⟨signature, 64⟩ : Region).Disjoint (modulusArea base)
  text : (⟨signature, 64⟩ : Region).Disjoint (textArea .add base)

theorem pool_read_limbs {m : Arm64.Memory} (base : Word)
    (words : ∀ i : Fin 17, m.read64 (base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]!)
    (first : Nat) (within : first + 4 ≤ 17) :
    readLimbs m (base + BitVec.ofNat 64 (8 * first)) = modulusLimbs first := by
  have known (j : Nat) (bound : j < 4) :
      m.read64 (base + BitVec.ofNat 64 (8 * first) + BitVec.ofNat 64 (8 * j)) =
        BitVec.ofNat 64 modulusWords[first + j]! := by
    have address : base + BitVec.ofNat 64 (8 * first) + BitVec.ofNat 64 (8 * j) =
        base + BitVec.ofNat 64 (8 * (first + j)) := by
      rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [address]
    exact words ⟨first + j, by omega⟩
  have at0 : m.read64 (base + BitVec.ofNat 64 (8 * first)) =
      BitVec.ofNat 64 modulusWords[first]! := by simpa using known 0 (by decide)
  simp only [readLimbs, modulusLimbs, at0, known 1 (by decide), known 2 (by decide), known 3 (by decide), Nat.reduceMul]

theorem pool_values {base root m} (images : Reduce.Images base root m) :
    (readLimbs m (base + 5912#64)).value = Crypto.Ed25519.ScalarAdd.order ∧
    Crypto.P256.ModMul.Modulus (readLimbs m (base + 5912#64)).value
      (m.read64 (base + 5912#64 + 32#64)).toNat ∧
    (readLimbs m (base + 5912#64 + 72#64)).value =
      Crypto.P256.ModMul.radix ^ 2 % Crypto.Ed25519.ScalarAdd.order := by
  have known := images.words
  rw [Reduce.pool_address] at known
  have order := pool_read_limbs _ known 0 (by decide)
  have inverse := known 4
  have square := pool_read_limbs _ known 9 (by decide)
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at order
  have orderEq := (congrArg Crypto.P256.ModAdd.Words.value order).trans order_words
  refine ⟨orderEq, ?_, (congrArg Crypto.P256.ModAdd.Words.value square).trans radix_squared_words⟩
  rw [orderEq]
  change m.read64 (base + 5912#64 + 32#64) = _ at inverse
  rw [inverse]
  exact ⟨by decide +kernel, by decide +kernel⟩

structure Geometry (slot : Slot) (base root signature : Word) (m : Arm64.Memory) : Prop where
  left : Reduce.Readable (leftArea slot root) m
  right : Reduce.Readable (rightArea slot base root) m
  modulus : Reduce.Readable (modulusArea base) m
  output : (resultArea slot root signature).Valid
  write : ∀ p, (resultArea slot root signature).Contains p → m.canWrite p 1 = true
  leftSeparate : (resultArea slot root signature).Disjoint (leftArea slot root)
  rightSeparate : (resultArea slot root signature).Disjoint (rightArea slot base root)
  modulusSeparate : (resultArea slot root signature).Disjoint (modulusArea base)
  textSeparate : (resultArea slot root signature).Disjoint (textArea slot base)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem geometry {slot base root signature m} (stack : HashStack root m)
    (images : Reduce.Images base root m) (destination : Destination root base signature m) :
    Geometry slot base root signature m := by
  have frame := stackRegion_valid root 1792 stack.space
  have mod := poolRegion_eq base ▸ images.pool
  have framePool := poolRegion_eq base ▸ images.stackPool
  have fromStack (off : Nat) (fits : off + 32 ≤ 1792) :
      Reduce.Readable (regionSlice (localFrame root) off 32) m :=
    ⟨regionSlice_valid _ _ _ frame fits, fun p h => stack.readable p (regionSlice_inside _ _ _ frame fits p h)⟩
  have leftFit : 1216 + slot.leftOffset + 32 ≤ 1792 := by cases slot <;> decide
  have outputInSignature {p : Word} (hit : (resultArea .add root signature).Contains p) :
      (⟨signature, 64⟩ : Region).Contains p :=
    regionSlice_inside _ _ _ destination.valid (by decide : 32 + 32 ≤ 64) p hit
  refine ⟨fromStack _ leftFit, ?_, mod, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases slot with
    | multiply => exact fromStack _ (by decide : 1216 + 288 + 32 ≤ 1792)
    | unscale =>
      exact ⟨regionSlice_valid _ _ _ mod.valid (by decide : 72 + 32 ≤ 136),
        fun p hit => mod.read p (regionSlice_inside _ _ _ mod.valid (by decide : 72 + 32 ≤ 136) p hit)⟩
    | add => exact fromStack _ (by decide : 1216 + 128 + 32 ≤ 1792)
  · cases slot
    · exact regionSlice_valid _ _ _ frame (by decide : 1216 + 320 + 32 ≤ 1792)
    · exact regionSlice_valid _ _ _ frame (by decide : 1216 + 128 + 32 ≤ 1792)
    · exact regionSlice_valid _ _ _ destination.valid (by decide : 32 + 32 ≤ 64)
  · intro p hit
    cases slot
    · exact stack.writable p (regionSlice_inside _ _ _ frame (by decide : 1216 + 320 + 32 ≤ 1792) p hit)
    · exact stack.writable p (regionSlice_inside _ _ _ frame (by decide : 1216 + 128 + 32 ≤ 1792) p hit)
    · exact destination.write p (outputInSignature hit)
  · intro p hit
    cases slot
    · exact regionSlices_disjoint _ (1216 + 0) 32 (1216 + 320) 32 frame
        (by decide) (by decide : 1216 + 320 + 32 ≤ 1792) p ⟨hit.2, hit.1⟩
    · exact regionSlices_disjoint _ (1216 + 128) 32 (1216 + 320) 32 frame
        (by decide) (by decide : 1216 + 320 + 32 ≤ 1792) p hit
    · exact destination.frame p ⟨outputInSignature hit.1, regionSlice_inside _ _ _ frame leftFit p hit.2⟩
  · intro p hit
    cases slot
    · exact regionSlices_disjoint _ (1216 + 288) 32 (1216 + 320) 32 frame
        (by decide) (by decide : 1216 + 320 + 32 ≤ 1792) p ⟨hit.2, hit.1⟩
    · exact framePool p ⟨regionSlice_inside _ _ _ frame (by decide : 1216 + 128 + 32 ≤ 1792) p hit.1,
        regionSlice_inside _ _ _ mod.valid (by decide : 72 + 32 ≤ 136) p hit.2⟩
    · exact destination.frame p ⟨outputInSignature hit.1, regionSlice_inside _ _ _ frame
        (by decide : 1216 + 128 + 32 ≤ 1792) p hit.2⟩
  · intro p hit
    cases slot
    · exact framePool p ⟨regionSlice_inside _ _ _ frame (by decide : 1216 + 320 + 32 ≤ 1792) p hit.1, hit.2⟩
    · exact framePool p ⟨regionSlice_inside _ _ _ frame (by decide : 1216 + 128 + 32 ≤ 1792) p hit.1, hit.2⟩
    · exact destination.pool p ⟨outputInSignature hit.1, hit.2⟩
  · intro p hit
    cases slot
    · exact images.stackText .multiply p
        ⟨regionSlice_inside _ _ _ frame (by decide : 1216 + 320 + 32 ≤ 1792) p hit.1, (textRegion_eq base .multiply (by intro h; cases h)).symm ▸ hit.2⟩
    · exact images.stackText .multiply p
        ⟨regionSlice_inside _ _ _ frame (by decide : 1216 + 128 + 32 ≤ 1792) p hit.1, (textRegion_eq base .multiply (by intro h; cases h)).symm ▸ hit.2⟩
    · exact destination.text p ⟨outputInSignature hit.1, hit.2⟩

#print axioms geometry
#print axioms pool_values

end Crypto.Ed25519.Sign.ARM64.Scalar
