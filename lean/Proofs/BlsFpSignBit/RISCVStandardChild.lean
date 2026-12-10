import Proofs.BlsFpSignBit.Arithmetic
import Reference.BlsFpSignBit
import Proofs.BlsFpSignBit.RISCVStandardNested
import Proofs.BlsFpCanonical.RISCVStandardResult

namespace Crypto.BlsFpSignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr BorrowAgreement)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (frameBase)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.Poly1305.RISCV64 (Op)

def childFinish {base : Addr} (c : Invocation base) := Crypto.BlsFpCanonical.RISCV64.StandardCall.finished c.child.cpu

abbrev ChildResult {base : Addr} (c : Invocation base) :=
  Crypto.BlsFpCanonical.RISCV64.StandardCall.Result c.child (childFinish c)

abbrev Product {base : Addr} (c : Invocation base) (w : Words) :=
  Crypto.BlsFpMul.RISCV64.StandardCall.SerialResult (Crypto.BlsFpCanonical.RISCV64.StandardCall.called c.child.cpu)
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplied c.child.cpu) w

theorem Invocation.child_path {base : Addr} (c : Invocation base) :
    ∃ a b d w, Crypto.BlsFpCanonical.RISCV64.StandardCall.Path c.child a b d ∧ Product c w ∧ ChildResult c := by
  obtain ⟨w, returned⟩ := c.child.native_mul
  obtain ⟨a, b, d, path⟩ := Crypto.BlsFpCanonical.RISCV64.StandardCall.native_path c.child w returned
  have result := Crypto.BlsFpCanonical.RISCV64.StandardCall.result_of_schedule c.child path returned (BorrowAgreement.refl _ _)
  exact ⟨a, b, d, w, path, returned, result⟩

theorem Invocation.child_return {base : Addr} (c : Invocation base) (result : ChildResult c) :
    (childFinish c).pc = continueAt base ∧
      (childFinish c).reg 2#5 = frameBase c.cpu ∧
      (childFinish c).reg 9#5 = (outputRegion c.cpu).base := by
  have keep : (childFinish c).reg 9#5 = (called c.cpu).reg 9#5 := result.calleeSaved 2
  exact ⟨result.pc.trans c.ready.link, result.sp.trans c.ready.sp, keep.trans c.ready.retained⟩

theorem Invocation.reference_after_sign {base : Addr} {c : Invocation base} (result : ChildResult c) :
    signWord (readLimbs (childFinish c).mem (frameBase c.cpu)) =
      reference (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes := by
  let input := readLimbs c.cpu.mem (inputRegion c.cpu).base
  let normalized := readLimbs (childFinish c).mem (frameBase c.cpu)
  have bytes := result.bytes
  change (readLimbs (childFinish c).mem (Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion (called c.cpu)).base).bytes =
    Crypto.BlsFpCanonical.referenceBytes
      (readLimbs (called c.cpu).mem (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion (called c.cpu)).base).bytes at bytes
  rw [child_output, child_input, c.read_words _ c.inputValid c.stackInput (by change 48 ≤ 48; decide)] at bytes
  change normalized.bytes = Crypto.BlsFpCanonical.referenceBytes input.bytes at bytes
  have valid : ofLE input.bytes < Crypto.BlsFpNeg.modulus := by
    rw [ofLE_words]
    exact c.inputCanonical
  have bound : normalized.value < Crypto.BlsFpNeg.modulus := by
    rw [← ofLE_words, bytes, Crypto.BlsFpCanonical.reference_eq _ valid, EthLib.Base.ByteOrder.ofLE_toLE]
    have reduced : ofLE input.bytes * Crypto.BlsFpMul.radixInverse % Crypto.BlsFpNeg.modulus <
        Crypto.BlsFpNeg.modulus := Nat.mod_lt _ (by decide +kernel)
    rw [Nat.mod_eq_of_lt (reduced.trans (by decide +kernel : Crypto.BlsFpNeg.modulus < 256 ^ 48))]
    exact reduced
  rw [sign_word_value normalized bound, reference_normalized _ valid, ← bytes, ofLE_words]

end Crypto.BlsFpSignBit.RISCV64.StandardCall
