import Proofs.Secp256k1Sign.RISCVStableCode
import Proofs.Secp256k1Sign.RISCVPointValues

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000

variable {sp base } {s t : CPU}

theorem Multiply.Context.transport (h : Multiply.Context base sp s)
    (same : Stable s.mem t.mem sp 992)
    (w : NativeWindow t.mem sp 992)
    (text : CodeClear sp 992 (PointMul.RISCV64.imagesAt base)) :
    Multiply.Context base sp t := by
  have table := ClearRange.region h.table.valid h.clear
  change ClearRange sp _ _ 304 at table
  exact {
    window := w
    clear := h.clear
    table := ⟨h.table.valid,fun p hp =>
      (same.read h.clear p hp).trans (h.table.read p hp)⟩
    tableAligned := h.tableAligned
    tablePrime := (congrArg Crypto.P256.ModAdd.Words.value (same.first table (by decide))).trans h.tablePrime
    tableInverse := (congrArg BitVec.toNat (same.word table 32 (by decide))).trans h.tableInverse
    tableCoefficient := (congrArg Crypto.P256.ModAdd.Words.value (same.block table 272 (by decide))).trans h.tableCoefficient
    tableOne := (congrArg Crypto.P256.ModAdd.Words.value (same.block table 40 (by decide))).trans h.tableOne
    loaded := stable_code same text h.loaded
    codeExtent := h.codeExtent
    executable := fun i => stable_exec same (text i) (h.executable i)
    geometry := h.geometry }

theorem Affine.Context.transport (h : Affine.Context base sp s)
    (same : Stable s.mem t.mem sp 992)
    (w : NativeWindow t.mem sp 992)
    (text : CodeClear sp 992 (PointAffine.RISCV64.imagesAt base))
    (padded : ∀ i, (work sp 992).Disjoint
      (ModPow.RISCV64.codeRegion (PointAffine.RISCV64.powerBase base) i)) :
    Affine.Context base sp t := by
  have table := ClearRange.region h.table.extent h.clear
  change ClearRange sp _ _ 104 at table
  have power := ClearRange.region h.exp.extent h.clearExp
  change ClearRange sp _ _ 32 at power
  exact {
    window := w
    clear := h.clear
    clearExp := h.clearExp
    table := ⟨h.table.extent,h.table.aligned,fun p hp =>
      (same.read h.clear p hp).trans (h.table.bytes p hp)⟩
    exp := ⟨h.exp.extent,h.exp.aligned,fun p hp =>
      (same.read h.clearExp p hp).trans (h.exp.bytes p hp)⟩
    code := stable_code same text h.code
    wrapperExec := stable_exec same (text .wrapper) h.wrapperExec
    codeExtent := h.codeExtent
    codeAligned := h.codeAligned
    codeExec := fun i => (same.exec (ClearRange.region (h.codeExtent i) (padded i))).trans (h.codeExec i)
    primeWord := (congrArg Crypto.P256.ModAdd.Words.value (same.first table (by decide))).trans h.primeWord
    inverseWord := (congrArg BitVec.toNat (same.word table 32 (by decide))).trans h.inverseWord
    oneWord := (congrArg Crypto.P256.ModAdd.Words.value (same.block table 40 (by decide))).trans h.oneWord
    exponentWord := (congrArg Crypto.P256.ModAdd.Words.value (same.first power (by decide))).trans h.exponentWord }

theorem point_stable {j u} (prep : PointPrepared j s t)
    (call : Entered (pointSite j) base t u) :
    Stable s.mem u.mem (s.reg 2) 992 := by
  rw [call.memory,prep.memory]
  exact Stable.refl _ _ _

end Crypto.Secp256k1.Sign.RISCV64
