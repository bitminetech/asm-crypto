import Proofs.BlsG1Compress.X86Emit
import Proofs.BlsG1Compress.X86ADXAfterSign
import Proofs.BlsG1Compress.ARMOutput

namespace Crypto.BlsG1Compress.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write byteView_read)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (read8_write8)

private theorem zero_reduce (w : Words) : w.orReduce = 0#64 ↔ w.value = 0 := by
  have orZero (a b : BitVec 64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  change w.orReduce = (0 : BitVec 64) ↔ _
  simp only [Words.orReduce, orZero, and_assoc]
  simp only [← BitVec.toNat_inj]
  change (w.w0.toNat = 0 ∧ w.w1.toNat = 0 ∧ w.w2.toNat = 0 ∧ w.w3.toNat = 0 ∧
    w.w4.toNat = 0 ∧ w.w5.toNat = 0) ↔ w.value = 0
  simp only [Words.value, Crypto.X25519.Add.B, Nat.reducePow]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    simp [h0, h1, h2, h3, h4, h5]
  · intro h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem head_memory (s : Cpu) (live : s.ms = none) : (headEnd s).mem = (captured s).mem := by
  have cap := capture_effect s live
  have fold := scan_effect (captured s) cap.live
  have mark := mark_effect (scanned (captured s)) fold.live
  have shape : headEnd s = marked (scanned (captured s)) := by
    simp [headEnd, head, Crypto.Poly1305.X86_64.execute_append, captured, scanned, marked]
  rw [shape, mark.memory, fold.memory]

theorem head_mask {base : Val} (c : Invocation base) : (headEnd c.cpu).regs.get .r12 =
    if (Crypto.BlsG1Affine.decode (point c.cpu)).isInfinity then 192#64 else 128#64 := by
  obtain ⟨events, run, seen⟩ := prefix_replay c
  have ctx := keeps_readonly c run
  have limbs := input_limbs c ctx 96 (by decide)
  rw [head_memory _ c.live] at limbs
  rw [(head_effect c).2, zMask, limbs, infinity_agrees _ c.canonical]
  simp only [zero_reduce, point, ofLE_words, decide_eq_true_eq]

theorem byte_of_limbs (m : Mem) (p : Val) (i : Fin 48) :
    (readLimbs m p).bytes[i.val] = UInt8.ofBitVec (m.read (p + BitVec.ofNat 64 i.val)) := by
  rw [limbs_view]
  exact Crypto.BlsG1Compress.ARM64.byte_of_readWords (byteView m) p i

private theorem write_byte_view (m : Mem) (p v : Val) :
    byteView (m.writeSize .b p v) = (byteView m).write8 p (v.setWidth 8) := by
  simp [Mem.writeSize, Mem.writeN, Size.bytes, byteView_write]

private theorem first_byte (old : UInt8) (infinity sign : Bool) :
    (Value.trunc .b (old.toBitVec.zeroExtend 64 |||
      ((BitVec.ofNat 64 sign.toNat <<< 5) ||| (if infinity then 192#64 else 128#64)))).setWidth 8 =
      (old ||| flags infinity sign).toBitVec := by
  cases infinity <;> cases sign <;>
    simp only [flags, UInt8.toBitVec_or, Value.trunc, Size.mask, Bool.toNat, Bool.false_eq_true, ↓reduceIte] <;>
    bv_kernel

set_option maxRecDepth 19000 in
theorem result_byte {base : Val} (c : Invocation base) {before s : Cpu} (body : AfterSign base c.cpu before s)
    (mask : s.regs.get .r12 = (headEnd c.cpu).regs.get .r12) :
    let p := Crypto.BlsG1Affine.decode (point c.cpu)
    (resultByte s).setWidth 8 = ((fieldBytes p.toAffine.1)[0] ||| flags p.isInfinity
      (EthLib.Cryptography.Bls.Fp.signBit p.toAffine.2)).toBitVec := by
  have data : (readLimbs s.mem (output c.cpu).base).bytes =
    fieldBytes (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.1 := Vector.toList_inj.mp body.encoding
  have at0 := byte_of_limbs s.mem (output c.cpu).base 0
  simp only [data, Fin.val_zero, BitVec.add_zero] at at0
  have readOctet (m : Mem) (p : Val) : m.readSize .b p = (m.read p).zeroExtend 64 := by
    simp [Mem.readSize, Mem.readN, Size.bytes]
  have signAt : s.regs.get .rsp + 96#64 = (signArea c.cpu).base := by
    rw [sign_area_eq, show s.regs.get .rsp = _ from body.cursor.stack]
  unfold resultByte
  rw [body.cursor.output, readOctet, signAt, body.sign, mask, head_mask c]
  have same : s.mem.read (output c.cpu).base = ((fieldBytes (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.1)[0]).toBitVec :=
    (congrArg UInt8.toBitVec at0).symm
  rw [same]
  exact first_byte _ _ _

set_option maxRecDepth 19000 in
set_option maxHeartbeats 7000000 in
theorem emitted_encoding {base : Val} (c : Invocation base) {before s : Cpu} (body : AfterSign base c.cpu before s)
    (mask : s.regs.get .r12 = (headEnd c.cpu).regs.get .r12) :
    (readLimbs (execute emit s).mem (output c.cpu).base).bytes = reference (point c.cpu) := by
  have data : (readLimbs s.mem (output c.cpu).base).bytes =
    fieldBytes (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.1 := Vector.toList_inj.mp body.encoding
  have facts := emit_effect s body.cursor.live
  rw [← native_reference (point c.cpu)]
  apply Vector.ext
  intro i bound
  rw [byte_of_limbs _ _ ⟨i, bound⟩, facts.memory, body.cursor.output, ← byteView_read, write_byte_view, read8_write8]
  by_cases first : i = 0
  · subst i
    simp [encode, result_byte c body mask]
  · have away : (output c.cpu).base + BitVec.ofNat 64 i ≠ (output c.cpu).base := by
      intro eq
      have zero : BitVec.ofNat 64 i = 0#64 := by bv_omega
      have n := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : i < 2^64)] at n
      exact first n
    rw [if_neg away, byteView_read, ← byte_of_limbs s.mem _ ⟨i, bound⟩, data]
    simp [encode, Vector.getElem_set, Ne.symm first]

end Crypto.BlsG1Compress.X86_64.ADX
