import Proofs.BlsG2Compress.ARMBody
import Proofs.BlsG2Compress.ARMFinish
import Proofs.BlsG2Compress.OutputMemory

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem output_affine {base : Address} (c : Invocation base) {s : State} (body : BodyResult base c.cpu s) :
    outputBytes s.mem (output c.cpu).base =
      quadraticBytes (Crypto.BlsG2Affine.decode (point c.cpu)).toAffine.1 := by
  have hiAddr : (Coefficient.high.destination c.cpu).base = (output c.cpu).base := by
    change (output c.cpu).base + 0#64 = _
    rw [BitVec.add_zero]
  have lowAddr : (Coefficient.low.destination c.cpu).base = (output c.cpu).base + 48#64 := rfl
  have hi := Vector.toList_inj.mp body.hi
  have low := Vector.toList_inj.mp body.lo
  rw [hiAddr] at hi
  rw [lowAddr] at low
  rw [output_halves, hi, low, quadratic_order]

theorem output_bit {base : Address} (c : Invocation base) {s : State} (body : BodyResult base c.cpu s) :
    let p := Crypto.BlsG2Affine.decode (point c.cpu)
    resultByte s = ((quadraticBytes p.toAffine.1)[0] |||
      flags p.isInfinity (EthLib.Cryptography.Bls.Fp2.signBit p.toAffine.2)).toBitVec := by
  apply resultByte_agrees
  · rw [body.cursor.output]
    have byte := congrArg (fun bytes : Vector UInt8 96 => bytes[0]) (output_affine c body)
    simp only [outputBytes, Vector.getElem_ofFn] at byte
    change UInt8.ofBitVec (s.mem.read8 ((output c.cpu).base + 0#64)) = _ at byte
    rw [BitVec.add_zero] at byte
    exact congrArg UInt8.toBitVec byte
  · exact body.infinity
  · rw [body.cursor.stack, ← show (signArea c.cpu).base = c.cpu.sp - 304#64 + 192#64 from
      congrArg Region.base (sign_area_eq c.cpu)]
    exact body.sign

set_option maxRecDepth 19000 in
set_option maxHeartbeats 8500000 in
theorem emitted_encoding {base : Address} (c : Invocation base) {s : State} (body : BodyResult base c.cpu s)
    (emitted : Emitted s (runDecoded emit s)) :
    outputBytes (runDecoded emit s).mem (output c.cpu).base = reference (point c.cpu) := by
  rw [← native_reference (point c.cpu)]
  apply Vector.ext
  intro i bound
  rw [outputBytes, Vector.getElem_ofFn, emitted.memory, body.cursor.output, read8_write8]
  by_cases first : i = 0
  · subst i
    simp [encode, output_bit c body]
  · have away : (output c.cpu).base + BitVec.ofNat 64 i ≠ (output c.cpu).base := by
      intro eq
      have zero : BitVec.ofNat 64 i = 0#64 := by bv_omega
      have n := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : i < 2^64)] at n
      exact first n
    rw [if_neg away]
    have original := congrArg (fun bytes : Vector UInt8 96 => bytes[i]) (output_affine c body)
    simp only [outputBytes, Vector.getElem_ofFn] at original
    rw [original]
    simp [encode, Vector.getElem_set, Ne.symm first]

end Crypto.BlsG2Compress.ARM64
