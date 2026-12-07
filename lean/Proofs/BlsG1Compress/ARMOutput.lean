import Proofs.BlsG1Compress.ARMBody
import Proofs.BlsG1Compress.ARMFinish

namespace Crypto.BlsG1Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X25519.Add (wordBytes)
open EthLib.Base.ByteOrder (toLE)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem read64_eq_of_cells savedRegister writeWords_word)

set_option maxRecDepth 19000 in
set_option maxHeartbeats 8000000 in
private theorem byte_of_readWord (m : Arm64.Memory) (p : Address) (i : Fin 8) :
    (wordBytes (m.read64 p))[i.val] = UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val)) := by
  rw [← Crypto.HMACSHA256.ARM64.read64_byte m p i]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp only [wordBytes, toLE, Vector.getElem_ofFn, UInt8.toBitVec_ofNat', BitVec.toNat_ofNat,
    BitVec.extractLsb'_toNat, UInt8.toBitVec_ofBitVec]

set_option maxRecDepth 19000 in
set_option maxHeartbeats 11000000 in
theorem byte_of_readWords (m : Arm64.Memory) (p : Address) (i : Fin 48) :
    (readWords m p).bytes[i.val] = UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val)) := by
  have offset (n : Nat) (fits : n ≤ i.val) :
      p + BitVec.ofNat 64 n + BitVec.ofNat 64 (i.val - n) = p + BitVec.ofNat 64 i.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le fits]
  have limit := i.isLt
  unfold Words.bytes readWords
  by_cases h0 : i.val < 8
  · rw [Vector.getElem_append_left h0]
    exact byte_of_readWord m p ⟨i.val, h0⟩
  rw [Vector.getElem_append_right _ (by omega)]
  by_cases h1 : i.val < 16
  · rw [Vector.getElem_append_left (by omega)]
    simpa only [offset 8 (by omega)] using byte_of_readWord m (p + 8#64) ⟨i.val-8, by omega⟩
  rw [Vector.getElem_append_right _ (by omega)]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases h2 : i.val < 24
  · rw [Vector.getElem_append_left (by omega)]
    simpa only [offset 16 (by omega)] using byte_of_readWord m (p + 16#64) ⟨i.val-16, by omega⟩
  rw [Vector.getElem_append_right _ (by omega)]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases h3 : i.val < 32
  · rw [Vector.getElem_append_left (by omega)]
    simpa only [offset 24 (by omega)] using byte_of_readWord m (p + 24#64) ⟨i.val-24, by omega⟩
  rw [Vector.getElem_append_right _ (by omega)]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases h4 : i.val < 40
  · rw [Vector.getElem_append_left (by omega)]
    simpa only [offset 32 (by omega)] using byte_of_readWord m (p + 32#64) ⟨i.val-32, by omega⟩
  rw [Vector.getElem_append_right _ (by omega)]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  simpa only [offset 40 (by omega)] using byte_of_readWord m (p + 40#64) ⟨i.val-40, by omega⟩

theorem output_bit {base : Address} (c : Invocation base) {s : State} (body : BodyResult base c.cpu s) :
    let before := fieldBytes (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.1
    let p := Crypto.BlsG1Affine.decode (point c.cpu)
    resultByte s = (before[0] ||| flags p.isInfinity (EthLib.Cryptography.Bls.Fp.signBit p.toAffine.2)).toBitVec := by
  have data : (readWords s.mem (output c.cpu).base).bytes =
      fieldBytes (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.1 := Vector.toList_inj.mp body.encoding
  apply resultByte_agrees
  · rw [body.cursor.output]
    have at0 := byte_of_readWords s.mem (output c.cpu).base 0
    simp only [data, Fin.val_zero, BitVec.add_zero] at at0
    exact (congrArg UInt8.toBitVec at0).symm
  · exact body.infinity
  · rw [body.cursor.stack, ← show (signArea c.cpu).base = c.cpu.sp - 208#64 + 96#64 from
      congrArg Region.base (sign_area_eq c.cpu)]
    exact body.sign

set_option maxRecDepth 19000 in
set_option maxHeartbeats 8500000 in
theorem emitted_encoding {base : Address} (c : Invocation base) {s : State} (body : BodyResult base c.cpu s)
    (emitted : Emitted s (runDecoded emit s)) :
    (readWords (runDecoded emit s).mem (output c.cpu).base).bytes = reference (point c.cpu) := by
  have data : (readWords s.mem (output c.cpu).base).bytes =
      fieldBytes (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.1 := Vector.toList_inj.mp body.encoding
  rw [← native_reference (point c.cpu)]
  apply Vector.ext
  intro i bound
  have here : i < 48 := bound
  rw [byte_of_readWords _ _ ⟨i, here⟩, emitted.memory, body.cursor.output, read8_write8]
  by_cases first : i = 0
  · subst i
    simp [encode, output_bit c body]
  · have away : (output c.cpu).base + BitVec.ofNat 64 i ≠ (output c.cpu).base := by
      intro eq
      have zero : BitVec.ofNat 64 i = 0#64 := by bv_omega
      have n := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : i < 2^64)] at n
      exact first n
    rw [if_neg away, ← byte_of_readWords s.mem _ ⟨i, here⟩, data]
    simp [encode, Vector.getElem_set, Ne.symm first]

end Crypto.BlsG1Compress.ARM64
