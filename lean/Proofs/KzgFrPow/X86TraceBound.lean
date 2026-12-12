import Proofs.KzgFrPow.X86Finish

namespace Crypto.Kzg.FrPow.X86_64
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

open X86

theorem pow_events_length (ops : List Instr) (s : Cpu) : (powEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp [powEvents, ih]

private theorem child_events_length (ops : List Instr) (s : Cpu) :
    (Crypto.Kzg.FrMul.X86_64.observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp [Crypto.Kzg.FrMul.X86_64.observe, ih]

theorem ProductSite.events_length (site : ProductSite) (s : Cpu) :
    (site.events s).length = 4 + Crypto.Kzg.FrMul.X86_64.program.length := by
  unfold ProductSite.events
  rw [List.length_append, pow_events_length, child_events_length]
  cases site <;> rfl

def roundBound : Nat := 2 * (4 + Crypto.Kzg.FrMul.X86_64.program.length) + 32

theorem round_events_bound (s : Cpu) (bit : Bool) : (roundEvents s bit).length ≤ roundBound := by
  unfold roundEvents beforeLatchEvents roundBound
  cases bit <;> simp only [Bool.false_eq_true, if_false, if_true, List.length_append,
    ProductSite.events_length, pow_events_length, show TestKind.round.code.length = 7 by decide,
    show TestKind.round.latch.length = 2 by decide, show copySquare.length = 4 by decide,
    List.length_cons, List.length_nil] <;> omega

theorem loop_events_bound (e : ExponentWords) (n : Nat) (s : Cpu) :
    (loopEventsFor e n s).length ≤ n * roundBound := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [loopEventsFor, List.length_append, Nat.succ_mul]
    have first := round_events_bound s (e.value.testBit n)
    have rest := ih (afterRound s (e.value.testBit n))
    omega

theorem scan_events_bound (e : ExponentWords) (n : Nat) (s : Cpu) : (scanEvents e n s).length ≤ n * 10 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h := ih (resumedScan s)
    cases c : e.value.testBit n <;> cases n <;>
      simp only [scanEvents, c, if_true, Bool.false_eq_true, if_false, List.length_append, pow_events_length,
        show TestKind.scan.code.length = 7 by decide, show TestKind.scan.latch.length = 2 by decide,
        List.length_cons, List.length_nil, Nat.succ_ne_zero] at *
    all_goals omega

def stepBound : Nat := 2700 + 256 * roundBound

theorem serial_bound (s : Cpu) : (serialEvents s).length ≤ stepBound := by
  have loop := loop_events_bound (exponentAt s) (rounds (exponentAt s).value 256)
    (scanOutput (exponentAt s) (initialized s))
  have bounded := Nat.mul_le_mul_right roundBound (rounds_le (exponentAt s).value 256)
  have scan := scan_events_bound (exponentAt s) 256 (initialized s)
  unfold serialEvents throughOutputEvents callerBodyEvents bodyEvents outputEvents finishEvents stepBound
  simp only [List.length_append, pow_events_length, show powerSetup.length = 38 by decide,
    show outputSetup.length = 18 by decide, show finishCode.length = 9 by decide]
  omega

end Crypto.Kzg.FrPow.X86_64
