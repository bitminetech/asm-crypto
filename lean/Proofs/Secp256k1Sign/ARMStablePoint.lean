import Proofs.Secp256k1Sign.ARMStableCode
import Proofs.Secp256k1Sign.ARMPointValues

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000

variable {sp base } {s t : State}

theorem Multiply.Context.transport (h : Multiply.Context base sp s)
    (same : Stable s.mem t.mem sp 928)
    (w : NativeWindow t.mem sp 928)
    (text : ∀ i, CodeClear sp 928 (PointMul.ARM64.imageAt base i)) :
    Multiply.Context base sp t := by
  have table := ClearRange.region h.table.valid h.clear
  change ClearRange sp _ _ 304 at table
  exact {
    window := w
    clear := h.clear
    table := ⟨h.table.valid,fun p hp =>
      (same.read h.clear p hp).trans (h.table.read p hp)⟩
    loaded := fun i => stable_code same (text i) (h.loaded i)
    primeWord := (congrArg Crypto.P256.ModAdd.Words.value (same.first table (by decide))).trans h.primeWord
    inverseWord := (congrArg BitVec.toNat (same.word table 32 (by decide))).trans h.inverseWord
    oneWord := (congrArg Crypto.P256.ModAdd.Words.value (same.block table 40 (by decide))).trans h.oneWord
    coefficientWord := (congrArg Crypto.P256.ModAdd.Words.value (same.block table 272 (by decide))).trans h.coefficientWord }

theorem Affine.Context.transport (h : Affine.Context base sp s)
    (same : Stable s.mem t.mem sp 928)
    (w : NativeWindow t.mem sp 928)
    (text : ∀ i, CodeClear sp 928 (PointAffine.ARM64.imageAt base i)) :
    Affine.Context base sp t := by
  have table := ClearRange.region h.table.valid h.clear
  change ClearRange sp _ _ 104 at table
  have power := ClearRange.region h.exponent.valid h.clearExp
  change ClearRange sp _ _ 32 at power
  exact {
    window := w
    clear := h.clear
    clearExp := h.clearExp
    clearPowerCode := h.clearPowerCode
    clearMultiplyCode := h.clearMultiplyCode
    constantsAlignment := h.constantsAlignment
    exponentAlignment := h.exponentAlignment
    table := ⟨h.table.valid,fun p hp =>
      (same.read h.clear p hp).trans (h.table.read p hp)⟩
    exponent := ⟨h.exponent.valid,fun p hp =>
      (same.read h.clearExp p hp).trans (h.exponent.read p hp)⟩
    powerCodeValid := h.powerCodeValid
    multiplyCodeValid := h.multiplyCodeValid
    loaded := fun i => stable_code same (text i) (h.loaded i)
    primeWord := (congrArg Crypto.P256.ModAdd.Words.value (same.first table (by decide))).trans h.primeWord
    inverseWord := (congrArg BitVec.toNat (same.word table 32 (by decide))).trans h.inverseWord
    oneWord := (congrArg Crypto.P256.ModAdd.Words.value (same.block table 40 (by decide))).trans h.oneWord
    exponentWord := (congrArg Crypto.P256.ModAdd.Words.value (same.first power (by decide))).trans h.exponentWord }

theorem point_stable {os j u} (prep : PointPrepared j s t)
    (call : Entered os (pointSite j) base t u) :
    Stable s.mem u.mem (s.sp) 928 := by
  rw [call.memory,prep.memory]
  exact Stable.refl _ _ _

end Crypto.Secp256k1.Sign.ARM64
