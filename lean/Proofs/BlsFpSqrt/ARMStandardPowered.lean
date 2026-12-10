import Proofs.BlsFpSqrt.ARMStandardPower
import Proofs.BlsFpSqrt.ARMStandardViewReplay
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restricted_read64)
open EthLib.Cryptography.Bls (Fp)


def candidateValue (s : State) : Nat :=
  fromFp (Fp.powNat (toFp (inputValue s)) exponent)

structure Powered {base : Address} (c : Invocation base) (out : State) : Prop where
  pc : out.pc = base + 56#64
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
  let read (s : State) := (readWords s.mem (Crypto.BlsFpPow.ARM64.Standard.exponentArea s).base).value
  have first := congrArg read (power_invocation_cpu c front)
  have rest : read (narrowedPower base c.cpu) = exponent := by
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
    (Crypto.BlsFpPow.ARM64.Standard.outputArea (powerInvocation c front).cpu).base = (candidateArea c.cpu).base :=
  congrArg Region.base ((congrArg Crypto.BlsFpPow.ARM64.Standard.outputArea (power_invocation_cpu c front)).trans
    (projected_candidate_area c))


theorem realize_power {base : Address} (c : Invocation base) {trace after : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) {out : State}
    (run : LinkedExecution (Crypto.BlsFpPow.ARM64.Standard.imageAt (powAt base)) (powerInvocation c front).cpu after out)
    (value : (readWords out.mem (Crypto.BlsFpPow.ARM64.Standard.outputArea (powerInvocation c front).cpu).base).value =
      Crypto.BlsFpPow.ARM64.Standard.powerValue (Crypto.BlsFpPow.ARM64.Standard.fpInput (powerInvocation c front)) (powerInvocation c front).exponentWords.value)
    (pc : out.pc = (powerInvocation c front).cpu.readReg64 .lr)
    (stack : out.sp = (powerInvocation c front).cpu.sp) (live : out.status = .Running)
    (saved : ∀ i : Fin 12, out.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) = (powerInvocation c front).cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)) :
    ∃ actual, LinkedExecution (imageAt base) (poweredEntry c.cpu) after actual ∧ Powered c actual := by
  have cpu := power_invocation_cpu c front
  obtain ⟨actual, path, viewed, outside⟩ := restore_linked_path (scope := powerScope base c.cpu) run (poweredEntry c.cpu) cpu
  rw [viewed] at value pc stack live saved
  have h := power_entry c.cpu c.pc
  have sameReg (r : Arm64.Reg) : (powerInvocation c front).cpu.readReg64 r = (poweredEntry c.cpu).readReg64 r :=
    (congrArg (fun s : State => s.readReg64 r) cpu).trans (narrow_reg base c.cpu r)
  have resultPC : actual.pc = base + 56#64 := (view_pc _ actual).symm.trans (pc.trans ((sameReg .lr).trans h.link))
  have resultSP : actual.sp = candidateAt c.cpu := (view_sp _ actual).symm.trans
      (stack.trans ((congrArg State.sp cpu).trans ((narrow_sp base c.cpu).trans h.stack)))
  have dst : actual.readReg64 .x19 = (outputArea c.cpu).base := by
    have savedRegister : Crypto.HMACSHA256.ARM64.savedRegister (2 : Fin 12).val = Arm64.Reg.x19 := by decide +kernel
    have kept := saved (2 : Fin 12)
    rw [savedRegister] at kept
    exact (view_reg _ actual _).symm.trans (kept.trans ((sameReg .x19).trans h.destination))
  have input : actual.readReg64 .x20 = (inputArea c.cpu).base := by
    have savedRegister : Crypto.HMACSHA256.ARM64.savedRegister (3 : Fin 12).val = Arm64.Reg.x20 := by decide +kernel
    have kept := saved (3 : Fin 12)
    rw [savedRegister] at kept
    exact (view_reg _ actual _).symm.trans (kept.trans ((sameReg .x20).trans h.retainedInput))
  have computed : (readWords actual.mem (candidateArea c.cpu).base).value = candidateValue c.cpu := by
    rw [result_address c front, words_in_view, argument_value c front, argument_input c front] at value
    exact value
  refine ⟨actual, embed_power path, ⟨resultPC, resultSP, dst, input, computed, (view_live _ _).symm.trans live, ?_⟩⟩
  intro p child candidate
  apply outside p
  change ¬((Crypto.BlsFpPow.ARM64.Standard.outputArea (poweredEntry c.cpu)).Contains p ∨
    (Crypto.BlsFpPow.ARM64.fullStack (poweredEntry c.cpu)).Contains p)
  rw [child_frame c, child_output c]
  exact fun h => h.elim candidate child

theorem power_completed {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    ∃ out after, LinkedExecution (imageAt base) (poweredEntry c.cpu) after out ∧ Powered c out := by
  obtain ⟨out, after, run, value, pc, stack, live, _, saved, _⟩ := Crypto.BlsFpPow.ARM64.Standard.serial (powAt base) (powerInvocation c front)
  obtain ⟨actual, path, facts⟩ := realize_power c front run value pc stack live saved
  exact ⟨actual, after, path, facts⟩
end Crypto.BlsFpSqrt.ARM64.Standard
