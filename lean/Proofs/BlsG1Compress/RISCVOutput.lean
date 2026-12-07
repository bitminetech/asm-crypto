import Proofs.BlsG1Compress.RISCVFinish
import Proofs.BlsG1Compress.RISCVAfterSign

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (read8_write8)

private theorem byte_of_limbs (m : Crypto.RISCV64.Memory) (p : Addr) (i : Fin 48) :
    (readLimbs m p).bytes[i.val] = UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val)) :=
  Crypto.BlsG1Compress.ARM64.byte_of_readWords m p i

private theorem set_flags (original : UInt8) (infinity sign : Bool) :
    (original.toBitVec.zeroExtend 64 ||| (if infinity then 192#64 else 128#64) |||
      (BitVec.ofNat 64 sign.toNat <<< 5)).setWidth 8 = (original ||| flags infinity sign).toBitVec := by
  cases infinity <;> cases sign <;>
    simp only [flags, UInt8.toBitVec_or, Bool.toNat, Bool.false_eq_true, ↓reduceIte] <;> bv_kernel

set_option maxRecDepth 17000 in
theorem output_byte {base : Addr} (c : Invocation base) {pre s : CPU} (result : AfterSign base c.cpu pre s) :
    let p := Crypto.BlsG1Affine.decode (point c.cpu)
    outputByte s = ((fieldBytes p.toAffine.1)[0] ||| flags p.isInfinity
      (EthLib.Cryptography.Bls.Fp.signBit p.toAffine.2)).toBitVec := by
  have encoding : (readLimbs s.mem (output c.cpu).base).bytes =
    fieldBytes (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.1 := Vector.toList_inj.mp result.encoding
  have first := byte_of_limbs s.mem (output c.cpu).base 0
  simp only [encoding, Fin.val_zero, BitVec.add_zero] at first
  have address : s.reg 2#5 + 96#64 = (signArea c.cpu).base := by rw [result.cursor.stack, sign_area_eq]
  have octet : s.mem.read8 (output c.cpu).base =
    ((fieldBytes (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.1)[0]).toBitVec :=
    (congrArg UInt8.toBitVec first).symm
  unfold outputByte
  rw [result.cursor.output, octet, address, result.sign, result.mask, head_mask c]
  exact set_flags _ _ _

set_option maxRecDepth 17000 in
set_option maxHeartbeats 5000000 in
theorem emitted_encoding {base : Addr} (c : Invocation base) {pre s : CPU} (result : AfterSign base c.cpu pre s) :
    (readLimbs (emitted s).mem (output c.cpu).base).bytes = reference (point c.cpu) := by
  have encoding : (readLimbs s.mem (output c.cpu).base).bytes =
    fieldBytes (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.1 := Vector.toList_inj.mp result.encoding
  rw [← native_reference (point c.cpu)]
  apply Vector.ext
  intro i bound
  rw [byte_of_limbs _ _ ⟨i, bound⟩, (emit_effect s).memory, result.cursor.output, read8_write8]
  by_cases first : i = 0
  · subst i
    simp [encode, output_byte c result]
  · have away : (output c.cpu).base + BitVec.ofNat 64 i ≠ (output c.cpu).base := by
      intro eq
      have zero : BitVec.ofNat 64 i = 0#64 := by bv_omega
      have n := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : i < 2^64)] at n
      exact first n
    rw [if_neg away, ← byte_of_limbs s.mem _ ⟨i, bound⟩, encoding]
    simp [encode, Vector.getElem_set, Ne.symm first]

end Crypto.BlsG1Compress.RISCV64
