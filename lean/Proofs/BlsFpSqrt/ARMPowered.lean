import Proofs.BlsFpSqrt.ARMPower
import Proofs.BlsFpPow.ARMABI

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_pc view_sp view_live restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open EthLib.Cryptography.Bls (Fp)


def candidateValue (s : State) : Nat :=
  fromFp (Fp.powNat (toFp (inputValue s)) exponent)

structure Powered {base : Address} (c : Invocation base) (out : State) : Prop where
  pc : out.pc = base + 52#64
  stack : out.sp = candidateAt c.cpu
  destination : out.readReg64 .x19 = (outputArea c.cpu).base
  retainedInput : out.readReg64 .x20 = (inputArea c.cpu).base
  value : (readWords out.mem (candidateArea c.cpu).base).value = candidateValue c.cpu
  live : out.status = .Running
  frame : ∀ p, ¬(childFrame c.cpu).Contains p → ¬(candidateArea c.cpu).Contains p →
    out.mem.cells p = (poweredEntry c.cpu).mem.cells p

private theorem words_in_view (sc : BorrowScope) (s : State) (p : Address) :
    readWords (view sc s).mem p = readWords s.mem p := by
  simp only [view_mem, readWords, restricted_read64]

theorem argument_value {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    (powerInvocation c front).exponentWords.value = exponent := by
  let read (s : State) := (readWords s.mem (Crypto.BlsFpPow.ARM64.exponentArea s).base).value
  have first := congrArg read (power_invocation_cpu c front)
  have rest : read (narrowedPower base c.cpu) = exponent := by
    dsimp only [read]
    rw [projected_exponent_area c, projected_word, saved_exponent c]
    exact c.exponentValue
  exact first.trans rest

private theorem argument_input {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    Crypto.BlsFpPow.ARM64.fpInput (powerInvocation c front) = toFp (inputValue c.cpu) := by
  let read (s : State) := (readWords s.mem (Crypto.BlsFpPow.ARM64.inputArea s).base).value
  have first := congrArg read (power_invocation_cpu c front)
  have rest : read (narrowedPower base c.cpu) = inputValue c.cpu := by
    dsimp only [read, inputValue]
    rw [projected_input_area c, projected_word, saved_input c]
  exact congrArg toFp (first.trans rest)

private theorem result_address {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    (Crypto.BlsFpPow.ARM64.outputArea (powerInvocation c front).cpu).base = (candidateArea c.cpu).base :=
  congrArg Region.base ((congrArg Crypto.BlsFpPow.ARM64.outputArea (power_invocation_cpu c front)).trans
    (projected_candidate_area c))

private theorem power_value {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) {out : State}
    (result : Crypto.BlsFpPow.ARM64.SerialResult (powerInvocation c front) (view (powerScope base c.cpu) out)) :
    (readWords out.mem (candidateArea c.cpu).base).value = candidateValue c.cpu := by
  have equation := result.result
  rw [result_address c front, words_in_view, argument_value c front] at equation
  have expected : Crypto.BlsFpPow.ARM64.tableValue (powerInvocation c front) exponent = candidateValue c.cpu :=
    congrArg (fun x => fromFp (Fp.powNat x exponent)) (argument_input c front)
  exact equation.trans expected

theorem realize_power {base : Address} (c : Invocation base) {trace after : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) {out : State}
    (run : LinkedExecution (Crypto.BlsFpPow.ARM64.imageAt (powAt base)) (powerInvocation c front).cpu after out)
    (result : Crypto.BlsFpPow.ARM64.SerialResult (powerInvocation c front) out) :
    ∃ actual, LinkedExecution (imageAt base) (poweredEntry c.cpu) after actual ∧ Powered c actual := by
  have cpu := power_invocation_cpu c front
  obtain ⟨actual, path, viewed, outside⟩ := restore_linked_path (scope := powerScope base c.cpu) run (poweredEntry c.cpu) cpu
  rw [viewed] at result
  have h := power_entry c.cpu c.pc
  have sameReg (r : Arm64.Reg) :
      (powerInvocation c front).cpu.readReg64 r = (poweredEntry c.cpu).readReg64 r :=
    (congrArg (fun s : State => s.readReg64 r) cpu).trans (narrow_reg base c.cpu r)
  have pc : actual.pc = base + 52#64 :=
    (view_pc _ actual).symm.trans (result.pc.trans ((sameReg .lr).trans h.link))
  have stack : actual.sp = candidateAt c.cpu :=
    (view_sp _ actual).symm.trans
      (result.stack.trans ((congrArg State.sp cpu).trans ((narrow_sp base c.cpu).trans h.stack)))
  have dst : actual.readReg64 .x19 = (outputArea c.cpu).base := by
    have savedRegister : Crypto.HMACSHA256.ARM64.savedRegister (2 : Fin 12).val = Arm64.Reg.x19 := by decide +kernel
    have kept := result.saved (2 : Fin 12)
    rw [savedRegister] at kept
    exact (view_reg _ actual _).symm.trans (kept.trans ((sameReg .x19).trans h.destination))
  have input : actual.readReg64 .x20 = (inputArea c.cpu).base := by
    have savedRegister : Crypto.HMACSHA256.ARM64.savedRegister (3 : Fin 12).val = Arm64.Reg.x20 := by decide +kernel
    have kept := result.saved (3 : Fin 12)
    rw [savedRegister] at kept
    exact (view_reg _ actual _).symm.trans (kept.trans ((sameReg .x20).trans h.retainedInput))
  refine ⟨actual, embed_power path, ⟨pc, stack, dst, input, power_value c front result, (view_live _ _).symm.trans result.live, ?_⟩⟩
  intro p child candidate
  apply outside p
  change ¬((Crypto.BlsFpPow.ARM64.outputArea (poweredEntry c.cpu)).Contains p ∨
    (Crypto.BlsFpPow.ARM64.fullStack (poweredEntry c.cpu)).Contains p)
  rw [child_frame c, child_output c]
  exact fun h => h.elim candidate child

theorem power_completed {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    ∃ out after, LinkedExecution (imageAt base) (poweredEntry c.cpu) after out ∧ Powered c out := by
  obtain ⟨out, after, run, result⟩ := Crypto.BlsFpPow.ARM64.serial (powerInvocation c front)
  obtain ⟨actual, path, value⟩ := realize_power c front run result
  exact ⟨actual, after, path, value⟩

end Crypto.BlsFpSqrt.ARM64
