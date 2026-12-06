import Proofs.BlsFpSqrt.X86Power
import Proofs.BlsFpSqrt.X86Decision

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fp)

def candidateValue (s : Cpu) := fromFp (Fp.powNat (toFp (inputValue s)) exponent)

theorem candidate_reduced (s : Cpu) : candidateValue s < modulus := fromFp_canonical _

structure Powered {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  pc : out.rip = base + 36#64
  live : out.ms = none
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp - 152#64
  savedInput : out.regs.get .rbp = (inputArea c.cpu).base
  savedOutput : out.regs.get .rbx = (outputArea c.cpu).base
  value : (Crypto.BlsFpMul.X86_64.readLimbs out.mem (candidateArea c.cpu).base).value = candidateValue c.cpu
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.read p = (pushedMemory c.cpu 6).read p
  unchanged : ∀ p, ¬(frame c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

private theorem bytes_value (w : Words) : ofLE (Crypto.BlsFpPow.X86_64.bytes w) = w.value := by
  rw [Crypto.BlsFpPow.X86_64.bytes, ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

theorem exponent_value {base : Val} (c : Invocation base) {front : List Event}
    (entry : WrapperReplay base c.authority c.cpu front (powerEntry base c.cpu)) :
    (powerInvocation c entry).exponentWords.value = exponent := by
  unfold Crypto.BlsFpPow.X86_64.Invocation.exponentWords
  change (Crypto.BlsFpMul.X86_64.readLimbs (powerEntry base c.cpu).mem
    (Crypto.BlsFpPow.X86_64.exponentArea (powerEntry base c.cpu)).base).value = _
  rw [power_exponent]
  have kept := limbs_kept _ _ _ c.literal.extent (by change 48 ≤ 48; decide)
    (fun p h => power_keeps_outside c p (fun owns => c.exclusiveShared p (.inl owns) (.inr (.inl h))))
  rw [kept]
  exact c.exponentMatch

private theorem caller_save {base : Val} (c : Invocation base) (r : GPR) (away : r ≠ .rsp) :
    (powerEntry base c.cpu).regs.get r = (entered c.cpu).regs.get r := by
  exact Regs.get_set_ne _ _ _ _ away.symm

set_option maxRecDepth 14000 in
theorem powered_value {base : Val} (c : Invocation base) {front events : List Event} {out : Cpu}
    (entry : WrapperReplay base c.authority c.cpu front (powerEntry base c.cpu))
    (path : Crypto.BlsFpPow.X86_64.Native (powerAt base) (powerAuthority c) (powerEntry base c.cpu) events out)
    (result : Crypto.BlsFpPow.X86_64.Result (powerInvocation c entry) out) : Powered c out := by
  have ready := prepare c.cpu c.active
  have arithmetic := congrArg ofLE result.value
  unfold Crypto.BlsFpPow.X86_64.resultBytes Crypto.BlsFpPow.reference Crypto.BlsFpPow.exponentValue at arithmetic
  rw [bytes_value, ofLE_toLE,
    Nat.mod_eq_of_lt ((fromFp_canonical _).trans (by decide : modulus < 256 ^ 48))] at arithmetic
  rw [Crypto.BlsFpPow.X86_64.inputBytes, Crypto.BlsFpPow.X86_64.exponentBytes, bytes_value, bytes_value,
    exponent_value c entry] at arithmetic
  change (Crypto.BlsFpMul.X86_64.readLimbs out.mem
      (Crypto.BlsFpPow.X86_64.outputArea (powerEntry base c.cpu)).base).value =
    fromFp (Fp.powNat (toFp (Crypto.BlsFpMul.X86_64.readLimbs (powerEntry base c.cpu).mem
      (Crypto.BlsFpPow.X86_64.baseArea (powerEntry base c.cpu)).base).value) exponent) at arithmetic
  rw [power_output c, power_input c, power_input_value] at arithmetic
  refine ⟨result.pc.trans (power_return c), result.live, ?_, ?_, ?_, arithmetic, ?_, ?_⟩
  · have step : out.regs.get .rsp = (powerEntry base c.cpu).regs.get .rsp + 8#64 := result.stack
    rw [step, power_stack c]
    bv_omega
  · exact (result.saves 1).trans ((caller_save c .rbp (by decide)).trans ready.savedInput)
  · exact (result.saves 0).trans ((caller_save c .rbx (by decide)).trans ready.savedOutput)
  · intro p inside
    have outside : ¬(powerScope base c.cpu).exclusive p := by
      rintro (scratch | output)
      · rw [power_frame c] at scratch
        exact regionSlices_disjoint (frame c.cpu) 0 936 1048 48 c.frame_valid
          (by decide) (by change 1048 + 48 ≤ 1096; decide) p ⟨scratch, inside⟩
      · rw [power_output c] at output
        exact regionSlices_disjoint (frame c.cpu) 944 48 1048 48 c.frame_valid
          (by decide) (by change 1048 + 48 ≤ 1096; decide) p ⟨output, inside⟩
    exact (path.keeps_unwritable p (fun w => outside w.2)).trans (power_keeps_saved c p inside)
  · intro p outside
    exact (path.keeps_unwritable p (fun w => outside (child_write_in_frame c p w.2))).trans
      (power_keeps_outside c p outside)

theorem power_serial {base : Val} (c : Invocation base) {front : List Event}
    (entry : WrapperReplay base c.authority c.cpu front (powerEntry base c.cpu)) :
    ∃ out events,
      Crypto.BlsFpPow.X86_64.Native (powerAt base) (powerAuthority c) (powerEntry base c.cpu) events out ∧
      Powered c out := by
  obtain ⟨out, events, path, value⟩ := Crypto.BlsFpPow.X86_64.serial (powerInvocation c entry)
  exact ⟨out, events, path, powered_value c entry path value⟩

end Crypto.BlsFpSqrt.X86_64
