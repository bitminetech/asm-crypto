import Proofs.KzgFrInverse.RISCVFinish

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Kzg.FrPow (ExponentWords inverseWords)

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op observations)

theorem observations_length (ops : List Op) (s : CPU) :
    (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp [observations, ih]

private theorem product_observations_length (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    (Crypto.Poly1305.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp [Crypto.Poly1305.RISCV64.observations, ih]

theorem ProductSite.events_length (site : ProductSite) (s : CPU) :
    (site.events s).length = 4 + Crypto.Kzg.FrMul.RISCV64.program.length := by
  unfold ProductSite.events
  simp only [List.length_append, observations_length, product_observations_length]
  have prefixLength : site.callCode.length = 4 := by cases site <;> rfl
  rw [prefixLength]

theorem copy_events_length (n : Nat) (s : CPU) : (copyEvents n s).length = 6 * n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [copyEvents, List.length_append, observations_length, ih, Nat.mul_succ]
    change 6 + 6 * n = 6 * n + 6
    omega

def roundBound : Nat := 2 * (4 + Crypto.Kzg.FrMul.RISCV64.program.length) + 9

theorem round_events_bound (s : CPU) (bit : Bool) : (roundEvents s bit).length ≤ roundBound := by
  unfold roundEvents beforeLatchEvents roundBound
  simp only [List.length_append, ProductSite.events_length, observations_length]
  have a : (readExponent TestSite.round).length = 7 := rfl
  have b : TestSite.round.latch.length = 2 := rfl
  have limit : (if bit then ProductSite.multiply.events (inspected s) else []).length ≤
      4 + Crypto.Kzg.FrMul.RISCV64.program.length := by
    cases bit <;> simp [ProductSite.events_length]
  omega

theorem loop_events_bound_for (e : ExponentWords) (n : Nat) (s : CPU) : (loopEventsFor e n s).length ≤ n * roundBound := by
  induction n generalizing s with
  | zero => simp only [loopEventsFor, List.length_nil, Nat.zero_mul, le_refl]
  | succ n ih =>
    simp only [loopEventsFor, List.length_append, Nat.succ_mul]
    have first := round_events_bound s (e.value.testBit n)
    have remaining := ih (afterRound s (e.value.testBit n))
    omega

abbrev loop_events_bound (n : Nat) (s : CPU) : (loopEvents n s).length ≤ n * roundBound :=
  loop_events_bound_for inverseWords n s

def serialBound : Nat := 163 + 255 * roundBound

set_option maxRecDepth 8192 in
theorem serial_events_bound (s : CPU) : (serialEvents s).length ≤ serialBound := by
  unfold serialEvents beforeInverseReturnEvents beforePowerReturnEvents enterScanEvents entryEvents inverseEnterEvents setupEvents bodyEvents scanEvents outputEvents
    powerFinishEvents inverseFinishEvents serialBound
  simp only [List.length_append, observations_length, copy_events_length]
  have provenance := loop_events_bound 255 (roundStart s)
  have i : (frame 0).length = 14 := rfl
  have p : (frame 64).length = 14 := rfl
  have c : inverseCallCode.length = 3 := rfl
  have proA : saveAndCopyCursors.length = 5 := rfl
  have proB : literalAndCopyCursors.length = 5 := rfl
  have table : (readExponent TestSite.scan).length = 7 := rfl
  have latch : TestSite.scan.latch.length = 2 := rfl
  have output : outputSetup.length = 3 := rfl
  have e1 : (epilogue 0).length = 15 := rfl
  have e2 : (epilogue 64).length = 15 := rfl
  have index : ([initialBit] : List Op).length = 1 := rfl
  omega

end Crypto.Kzg.FrInverse.RISCV64
