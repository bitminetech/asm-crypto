import Proofs.BlsFpToBytes.RISCVStandardEncoded
import Proofs.BlsFpToBytes.RISCVStandardNested
import Proofs.BlsFpCanonical.RISCVStandardResult

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr BorrowAgreement)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (frameBase)
open Crypto.BlsFpNeg (Words)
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

theorem Invocation.encoding_input {base : Addr} (c : Invocation base) (result : ChildResult c) :
    EncodingInput (childFinish c) := by
  obtain ⟨_, sp, out⟩ := c.child_return result
  constructor
  · rw [sp]; exact c.scratch_region.1
  · rw [out]; exact c.outputValid
  · rw [sp, out]
    exact fun p ⟨a,b⟩ => c.stackOutput p ⟨c.scratch_region.2 _ a, b⟩

end Crypto.BlsFpToBytes.RISCV64.StandardCall
