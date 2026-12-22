import Proofs.Secp256k1Sign.X86StableCode
import Proofs.Secp256k1Sign.X86PointValues

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000

variable {sp base a } {s t : Cpu}

theorem Multiply.Context.transport (h : Multiply.Context base sp a s)
    (same : Stable (byteView s.mem) (byteView t.mem) sp 920) :
    Multiply.Context base sp a t := by
  have table := ClearRange.region h.tableRead.valid h.clear
  change ClearRange sp _ _ 304 at table
  exact {
    window := h.window
    clear := h.clear
    tableRead := h.tableRead
    tableReadonly := h.tableReadonly
    primeWord := (congrArg Crypto.P256.ModAdd.Words.value (same.first table (by decide))).trans h.primeWord
    inverseWord := by
      have old := h.inverseWord
      rw [byteView_read64] at old ⊢
      exact (congrArg BitVec.toNat (same.word table 32 (by decide))).trans old
    coefficientWord := (congrArg Crypto.P256.ModAdd.Words.value (same.block table 272 (by decide))).trans h.coefficientWord
    oneWord := (congrArg Crypto.P256.ModAdd.Words.value (same.block table 40 (by decide))).trans h.oneWord
    code := fun i => stable_code same h.window ⟨(h.executable i).code,(h.executable i).separate⟩ (h.code i)
    executable := h.executable
    extents := h.extents
    canonicalCode := h.canonicalCode }

theorem Affine.Context.transport (h : Affine.Context base sp a s)
    (same : Stable (byteView s.mem) (byteView t.mem) sp 920) :
    Affine.Context base sp a t := by
  have table := ClearRange.region h.table.extent h.clear
  change ClearRange sp _ _ 104 at table
  have power := ClearRange.region h.exp.extent h.clearExp
  change ClearRange sp _ _ 32 at power
  exact {
    window := h.window
    clear := h.clear
    clearExp := h.clearExp
    powerCanonical := h.powerCanonical
    powerReturnCanonical := h.powerReturnCanonical
    table := h.table
    exp := h.exp
    code := fun i => stable_code same h.window (h.access i) (h.code i)
    access := h.access
    powerCodeValid := h.powerCodeValid
    multiplyCodeValid := h.multiplyCodeValid
    primeWord := by
      have old := h.primeWord
      rw [x86_limbs] at old ⊢
      exact (congrArg Crypto.P256.ModAdd.Words.value (same.first table (by decide))).trans old
    inverseWord := by
      have old := h.inverseWord
      rw [byteView_read64] at old ⊢
      exact (congrArg BitVec.toNat (same.word table 32 (by decide))).trans old
    oneWord := by
      have old := h.oneWord
      rw [x86_limbs] at old ⊢
      exact (congrArg Crypto.P256.ModAdd.Words.value (same.block table 40 (by decide))).trans old
    exponentWord := by
      have old := h.exponentWord
      rw [x86_limbs] at old ⊢
      exact (congrArg Crypto.P256.ModAdd.Words.value (same.first power (by decide))).trans old }

theorem point_stable {os j u} (w : Space (s.regs.get .rsp) 920)
    (prep : PointPrepared j s t)
    (call : Entered os (pointSite j) base t u) :
    Stable (byteView s.mem) (byteView u.mem) (s.regs.get .rsp) 920 := by
  rw [call.memory,prep.memory,prep.saved .rsp (by decide) (by decide) (by decide) (by decide),byteView_write64]
  exact Stable.push w (by decide) _

end Crypto.Secp256k1.Sign.X86_64
