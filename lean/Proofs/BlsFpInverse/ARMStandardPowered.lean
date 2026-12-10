import Proofs.BlsFpInverse.ARMStandardPower
import Proofs.BlsFpPow.ARMStandardFunctional

namespace Crypto.BlsFpInverse.ARM64.Standard

open Crypto.BlsFpInverse.Standard

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_pc view_sp view_live restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open EthLib.Cryptography.Bls (Fp)


def inverseValue (s : State) : Nat :=
  fromFp (toFp (inputValue s)).inverse

structure Powered {base : Address} (c : Invocation base) (out : State) : Prop where
  pc : out.pc = base + 48#64
  stack : out.sp = c.cpu.sp - 96#64
  value : (readWords out.mem (outputArea c.cpu).base).value = inverseValue c.cpu
  live : out.status = .Running
  frame : ∀ p, ¬(childFrame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    out.mem.cells p = (poweredEntry c.cpu).mem.cells p

private theorem words_in_view (sc : BorrowScope) (s : State) (p : Address) :
    readWords (view sc s).mem p = readWords s.mem p := by
  simp only [view_mem, readWords, restricted_read64]

theorem argument_value {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    (powerInvocation c front).exponentWords.value = Fp.modulus - 2 := by
  let read (s : State) := (readWords s.mem (Crypto.BlsFpPow.ARM64.Standard.exponentArea s).base).value
  have first := congrArg read (power_invocation_cpu c front)
  have rest : read (narrowedPower base c.cpu) = Fp.modulus - 2 := by
    dsimp only [read]
    rw [projected_exponent_area c, projected_word, saved_exponent c]
    exact c.exponentValue
  exact first.trans rest

private theorem argument_input {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    Crypto.BlsFpPow.ARM64.Standard.fpInput (powerInvocation c front) = toFp (inputValue c.cpu) := by
  let read (s : State) := (readWords s.mem (Crypto.BlsFpPow.ARM64.Standard.inputArea s).base).value
  have first := congrArg read (power_invocation_cpu c front)
  have rest : read (narrowedPower base c.cpu) = inputValue c.cpu := by
    dsimp only [read, inputValue]
    rw [projected_input_area c, projected_word, saved_input c]
  exact congrArg toFp (first.trans rest)

private theorem result_address {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    (Crypto.BlsFpPow.ARM64.Standard.outputArea (powerInvocation c front).cpu).base = (outputArea c.cpu).base :=
  congrArg Region.base ((congrArg Crypto.BlsFpPow.ARM64.Standard.outputArea (power_invocation_cpu c front)).trans
    (projected_output_area c))

private theorem power_value {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) {out : State}
    (result : Crypto.BlsFpPow.ARM64.Standard.FunctionalResult (powerInvocation c front) (view (powerScope base c.cpu) out)) :
    (readWords out.mem (outputArea c.cpu).base).value = inverseValue c.cpu := by
  have equation := congrArg EthLib.Base.ByteOrder.ofLE result.value
  rw [Crypto.BlsFpPow.ARM64.Standard.resultBytes, Crypto.BlsFpPow.ARM64.Standard.decode_encoded,
    result_address c front, words_in_view] at equation
  unfold Crypto.BlsFpPow.reference Crypto.BlsFpPow.exponentValue at equation
  rw [Crypto.BlsFpPow.ARM64.Standard.inputBytes, Crypto.BlsFpPow.ARM64.Standard.exponentBytes,
    Crypto.BlsFpPow.ARM64.Standard.decode_encoded, Crypto.BlsFpPow.ARM64.Standard.decode_encoded,
    argument_value c front, pow_eq_inverse, EthLib.Base.ByteOrder.ofLE_toLE,
    Nat.mod_eq_of_lt (show fromFp (_ : Fp) < 256 ^ 48 from lt_trans (show fromFp (_ : Fp) < Fp.modulus from (show Fp from _).lt) (by decide))] at equation
  exact equation.trans (congrArg (fun a : Fp => fromFp a.inverse) (argument_input c front))

theorem realize_power {base : Address} (c : Invocation base) {trace after : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) {out : State}
    (run : LinkedExecution (Crypto.BlsFpPow.ARM64.Standard.imageAt (powAt base)) (powerInvocation c front).cpu after out)
    (result : Crypto.BlsFpPow.ARM64.Standard.FunctionalResult (powerInvocation c front) out) :
    ∃ actual, LinkedExecution (imageAt base) (poweredEntry c.cpu) after actual ∧ Powered c actual := by
  have cpu := power_invocation_cpu c front
  obtain ⟨actual, path, viewed, outside⟩ := restore_linked_path (scope := powerScope base c.cpu) run (poweredEntry c.cpu) cpu
  rw [viewed] at result
  have h := power_entry c.cpu c.pc
  have sameReg (r : Arm64.Reg) :
      (powerInvocation c front).cpu.readReg64 r = (poweredEntry c.cpu).readReg64 r :=
    (congrArg (fun s : State => s.readReg64 r) cpu).trans (narrow_reg base c.cpu r)
  have pc : actual.pc = base + 48#64 :=
    (view_pc _ actual).symm.trans (result.returns.trans ((sameReg .lr).trans h.link))
  have stack : actual.sp = c.cpu.sp - 96#64 :=
    (view_sp _ actual).symm.trans
      (result.abi.stack.trans ((congrArg State.sp cpu).trans ((narrow_sp base c.cpu).trans h.stack)))
  refine ⟨actual, embed_power path,
    ⟨pc, stack, power_value c front result, (view_live _ _).symm.trans result.active, ?_⟩⟩
  intro p child candidate
  apply outside p
  change ¬((Crypto.BlsFpPow.ARM64.Standard.outputArea (poweredEntry c.cpu)).Contains p ∨
    (Crypto.BlsFpPow.ARM64.fullStack (poweredEntry c.cpu)).Contains p)
  rw [child_frame c, child_output c]
  exact fun h => h.elim candidate child

theorem power_completed {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    ∃ out after, LinkedExecution (imageAt base) (poweredEntry c.cpu) after out ∧ Powered c out := by
  obtain ⟨out, after, run, result⟩ := Crypto.BlsFpPow.ARM64.Standard.functional (powAt base) (powerInvocation c front)
  obtain ⟨actual, path, value⟩ := realize_power c front run result
  exact ⟨actual, after, path, value⟩

end Crypto.BlsFpInverse.ARM64.Standard
