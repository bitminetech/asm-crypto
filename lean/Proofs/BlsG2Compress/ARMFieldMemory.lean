import Proofs.BlsG2Compress.ARMAffine
import Proofs.BlsFp12Mul.ARMViewReplay

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State Program)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read restricted_write restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

private theorem rxCell {m : Arm64.Memory} {sc : BorrowScope} {p : Address}
    (held : sc.protected p) (perm : m.perm p = some Arm64.Perm.rx) :
    (restrictMem sc m).cells p = m.cells p := by
  classical
  cases has : m.cells p with
  | none => simp [restrictMem, has]
  | some cell =>
    obtain ⟨bits, value⟩ := cell
    cases bits with
    | none => simp [restrictMem, restrictPerm, has, held]
    | some bits =>
      have eq : bits.rwx = Arm64.Perm.rx := by simpa [Arm64.Memory.perm, has] using perm
      have w : bits.w = false := congrArg Arm64.Perm.w eq
      cases bits
      simp_all [restrictMem, restrictPerm]

theorem field_code_view {m : Arm64.Memory} {sc : BorrowScope} {image : Program}
    (loaded : image.CodeLoaded m)
    (included : ∀ i < image.code.length, sc.protected (image.base + BitVec.ofNat 64 i)) :
    image.CodeLoaded (restrictMem sc m) := by
  apply codeLoaded_of_cells loaded
  intro i hi
  obtain ⟨_, perm, _⟩ := (codeLoaded_iff.mp loaded).2.2 i hi
  exact rxCell (included i hi) perm

theorem field_read_view {m : Arm64.Memory} {sc : BorrowScope} {p : Address}
    (included : sc.protected p) (grant : m.canRead p 1 = true) :
    (restrictMem sc m).canRead p 1 = true := by
  rw [restricted_read]
  · exact grant
  · intro i hi
    have zero : i = 0 := by omega
    subst i
    simpa only [BitVec.add_zero] using included

theorem field_write_view {m : Arm64.Memory} {sc : BorrowScope} {p : Address}
    (included : sc.exclusive p) (grant : m.canWrite p 1 = true) :
    (restrictMem sc m).canWrite p 1 = true := by
  rw [restricted_write]
  · exact grant
  · intro i hi
    have zero : i = 0 := by omega
    subst i
    simpa only [BitVec.add_zero] using included

theorem field_words_view (m : Arm64.Memory) (sc : BorrowScope) (p : Address) :
    readWords (restrictMem sc m) p = readWords m p := by
  simp only [readWords, restricted_read64]

private theorem fold_size (items : List (Array UInt8)) (start : Array UInt8) :
    (items.foldl (· ++ ·) start).size = items.foldl (fun n bytes => n + bytes.size) start.size := by
  induction items generalizing start with
  | nil => rfl
  | cons first rest next => simp only [List.foldl_cons, next, Array.size_append]

private theorem routine_size (base : Address) (items : List (Array UInt8)) :
    (Crypto.Poly1305.ARM64.routineImage items base).code.length =
      items.foldl (fun n bytes => n + bytes.size) 0 := by
  simp [Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, fold_size]

theorem field_image_base (base : Address) (i : BytesImage) :
    (imageAt base (.toBytes i)).base = (Image.area base (.toBytes i)).base := by cases i <;> rfl

theorem field_image_size (base : Address) (i : BytesImage) :
    (imageAt base (.toBytes i)).code.length = (Image.area base (.toBytes i)).bytes := by
  cases i
  · exact (routine_size _ _).trans (by change _ = 124; decide +kernel)
  · exact (routine_size _ _).trans (by change _ = 88; decide +kernel)
  · exact (routine_size _ _).trans (by change _ = 1804; decide +kernel)

theorem sign_image_base (base : Address) (i : SignImage) :
    (imageAt base (.signBit i)).base = (Image.area base (.signBit i)).base := by
  cases i with
  | wrapper => rfl
  | sign r => cases r <;> rfl

theorem sign_image_size (base : Address) (i : SignImage) :
    (imageAt base (.signBit i)).code.length = (Image.area base (.signBit i)).bytes := by
  cases i with
  | wrapper => exact (routine_size _ _).trans (by change _ = 168; decide +kernel)
  | sign r =>
    cases r
    · exact (routine_size _ _).trans (by change _ = 160; decide +kernel)
    · exact (routine_size _ _).trans (by change _ = 88; decide +kernel)
    · exact (routine_size _ _).trans (by change _ = 1804; decide +kernel)

set_option maxRecDepth 14000 in
theorem bytes_pool_eq (base : Address) :
    Crypto.BlsFpToBytes.ARM64.constantsRegion (Callee.toHigh.base base) = modulusArea base := by
  unfold Crypto.BlsFpToBytes.ARM64.constantsRegion Crypto.BlsFpCanonical.ARM64.constantsRegion
    Crypto.BlsFpCanonical.ARM64.multiplyBase
    Crypto.BlsFpToBytes.ARM64.canonicalBase Crypto.BlsFpMul.ARM64.modulusRegion modulusArea
    Crypto.BlsFpInverse.ARM64.modulusArea Crypto.BlsFpInverse.ARM64.mulAt Crypto.BlsFpInverse.ARM64.powAt
    Crypto.BlsFpPow.ARM64.productBase inverseAddress Crypto.BlsG2Affine.ARM64.inverseBase
    Crypto.BlsG2Affine.ARM64.childBase Crypto.BlsFp2Inverse.ARM64.inverseAt
    Crypto.BlsFp2Inverse.ARM64.operationAt Crypto.BlsFp2Inverse.Operation.armDelta Callee.base
  simp only [BitVec.add_assoc]
  have same : BitVec.ofInt 64 Callee.toHigh.delta + (BitVec.ofInt 64 Crypto.BlsFpToBytes.arm64CanonicalDelta +
      (BitVec.ofInt 64 Crypto.BlsFpCanonical.arm64MulDelta + BitVec.ofNat 64 Crypto.BlsFpMul.arm64ModulusOffset)) =
      BitVec.ofInt 64 Callee.affine.delta + (BitVec.ofInt 64 Crypto.BlsG2Affine.arm64InverseDelta +
        (BitVec.ofInt 64 Crypto.BlsFp2Inverse.arm64InverseDelta + (BitVec.ofInt 64 Crypto.BlsFpInverse.arm64PowDelta + (BitVec.ofInt 64 Crypto.BlsFpPow.arm64MulDelta +
          BitVec.ofNat 64 Crypto.BlsFpMul.arm64ModulusOffset)))) := by decide +kernel
  rw [same]
  simp only [Crypto.BlsFpMul.ARM64.modulusRegion, BitVec.add_assoc]

set_option maxRecDepth 14000 in
theorem sign_pool_eq (base : Address) :
    Crypto.BlsFpSignBit.ARM64.constantsRegion
      (Crypto.BlsFp2SignBit.ARM64.signBase (Callee.signBit.base base)) = modulusArea base := by
  unfold Crypto.BlsFpSignBit.ARM64.constantsRegion Crypto.BlsFpCanonical.ARM64.constantsRegion
    Crypto.BlsFpCanonical.ARM64.multiplyBase
    Crypto.BlsFpSignBit.ARM64.canonicalBase Crypto.BlsFp2SignBit.ARM64.signBase
    Crypto.BlsFpMul.ARM64.modulusRegion modulusArea
    Crypto.BlsFpInverse.ARM64.modulusArea Crypto.BlsFpInverse.ARM64.mulAt Crypto.BlsFpInverse.ARM64.powAt
    Crypto.BlsFpPow.ARM64.productBase inverseAddress Crypto.BlsG2Affine.ARM64.inverseBase
    Crypto.BlsG2Affine.ARM64.childBase Crypto.BlsFp2Inverse.ARM64.inverseAt
    Crypto.BlsFp2Inverse.ARM64.operationAt Crypto.BlsFp2Inverse.Operation.armDelta Callee.base
  simp only [BitVec.add_assoc]
  have same : BitVec.ofInt 64 Callee.signBit.delta + (BitVec.ofInt 64 Crypto.BlsFp2SignBit.arm64SignDelta +
      (BitVec.ofInt 64 Crypto.BlsFpSignBit.arm64CanonicalDelta +
        (BitVec.ofInt 64 Crypto.BlsFpCanonical.arm64MulDelta + BitVec.ofNat 64 Crypto.BlsFpMul.arm64ModulusOffset))) =
      BitVec.ofInt 64 Callee.affine.delta + (BitVec.ofInt 64 Crypto.BlsG2Affine.arm64InverseDelta +
        (BitVec.ofInt 64 Crypto.BlsFp2Inverse.arm64InverseDelta + (BitVec.ofInt 64 Crypto.BlsFpInverse.arm64PowDelta + (BitVec.ofInt 64 Crypto.BlsFpPow.arm64MulDelta +
          BitVec.ofNat 64 Crypto.BlsFpMul.arm64ModulusOffset)))) := by decide +kernel
  rw [same]
  simp only [Crypto.BlsFpMul.ARM64.modulusRegion, BitVec.add_assoc]

end Crypto.BlsG2Compress.ARM64
