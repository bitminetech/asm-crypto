import Proofs.BlsFpInverse.X86StandardPower

namespace Crypto.BlsFpInverse.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fp)

private theorem fromFp_canonical (a : Fp) : fromFp a < modulus := a.lt

def inverseValue (s : Cpu) := fromFp (toFp (inputValue s)).inverse

theorem candidate_reduced (s : Cpu) : inverseValue s < modulus := fromFp_canonical _

structure Powered {fast : Bool} {base : Val} (c : Invocation fast base) (out : Cpu) : Prop where
  pc : out.rip = base + 35#64
  live : out.ms = none
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  value : (Crypto.BlsFpMul.X86_64.readLimbs out.mem (outputArea c.cpu).base).value = inverseValue c.cpu
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.read p = (pushedMemory c.cpu 6).read p
  unchanged : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

private theorem bytes_value (w : Words) : ofLE (Crypto.BlsFpPow.X86_64.Standard.bytes w) = w.value := by
  rw [Crypto.BlsFpPow.X86_64.Standard.bytes, ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

theorem exponent_value {fast : Bool} {base : Val} (c : Invocation fast base) {front : List Event}
    (entry : WrapperReplay fast base c.authority c.cpu front (powerEntry fast base c.cpu)) :
    (powerInvocation c entry).exponentWords.value = Fp.modulus - 2 := by
  unfold Crypto.BlsFpPow.X86_64.Standard.Invocation.exponentWords
  change (Crypto.BlsFpMul.X86_64.readLimbs (powerEntry fast base c.cpu).mem
    (Crypto.BlsFpPow.X86_64.Standard.exponentArea (powerEntry fast base c.cpu)).base).value = _
  rw [power_exponent]
  have kept := limbs_kept _ _ _ c.literal.extent (by change 48 ≤ 48; decide)
    (fun p h => power_keeps_outside c p (fun owns => c.exclusiveShared p (.inl owns) (.inr (.inl h))))
  rw [kept]
  exact c.exponentMatch

set_option maxRecDepth 14000 in
theorem powered_value {fast : Bool} {base : Val} (c : Invocation fast base) {front events : List Event} {out : Cpu}
    (entry : WrapperReplay fast base c.authority c.cpu front (powerEntry fast base c.cpu))
    (path : Crypto.BlsFpPow.X86_64.Standard.Native fast (powAt fast base) (powerAuthority c) (powerEntry fast base c.cpu) events out)
    (result : Crypto.BlsFpPow.X86_64.Standard.Result (powerInvocation c entry) out) : Powered c out := by
  have arithmetic := congrArg ofLE result.value
  unfold Crypto.BlsFpPow.X86_64.Standard.resultBytes Crypto.BlsFpPow.reference Crypto.BlsFpPow.exponentValue at arithmetic
  rw [bytes_value, ofLE_toLE,
    Nat.mod_eq_of_lt ((fromFp_canonical _).trans (by decide : modulus < 256 ^ 48))] at arithmetic
  rw [Crypto.BlsFpPow.X86_64.Standard.inputBytes, Crypto.BlsFpPow.X86_64.Standard.exponentBytes, bytes_value, bytes_value,
    exponent_value c entry] at arithmetic
  change (Crypto.BlsFpMul.X86_64.readLimbs out.mem
      (Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry fast base c.cpu)).base).value =
    fromFp (Fp.powNat (toFp (Crypto.BlsFpMul.X86_64.readLimbs (powerEntry fast base c.cpu).mem
      (Crypto.BlsFpPow.X86_64.Standard.baseArea (powerEntry fast base c.cpu)).base).value) (Fp.modulus - 2)) at arithmetic
  rw [power_output c, power_input c, power_input_value, pow_eq_inverse] at arithmetic
  refine ⟨result.pc.trans (power_return c), result.live, ?_, arithmetic, ?_, ?_⟩
  · have step : out.regs.get .rsp = (powerEntry fast base c.cpu).regs.get .rsp + 8#64 := result.stack
    rw [step, power_stack c]
    bv_omega
  · intro p inside
    have outside : ¬(powerScope fast base c.cpu).exclusive p := by
      rintro (scratch | output)
      · rw [power_frame c] at scratch
        exact regionSlices_disjoint (frame c.cpu) 0 936 952 48 c.frame_valid
          (by decide) (by change 952 + 48 ≤ 1000; decide) p ⟨scratch, inside⟩
      · rw [power_output c] at output
        exact c.stackOutput p ⟨regionSlice_inside _ _ _ c.frame_valid
          (by change 952 + 48 ≤ 1000; decide) p inside, output⟩
    exact (path.keeps_unwritable p (fun w => outside w.2)).trans (power_keeps_saved c p inside)
  · intro p outside noOutput
    exact (path.keeps_unwritable p (fun w => (child_exclusive c p w.2).elim outside noOutput)).trans
      (power_keeps_outside c p outside)


end Crypto.BlsFpInverse.X86_64.Standard
