import Proofs.KzgFrInverse.X86Finish

namespace Crypto.Kzg.FrInverse.X86_64

open Crypto.Kzg.FrPow (ExponentWords inverseWords)

open X86
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrMul.X86_64 (observe program)
open Crypto.HMACSHA256.X86_64 (returnCode)

theorem public_length (ops : List Instr) (s : Cpu) : (publicEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [publicEvents, List.length_cons, ih]

theorem multiply_length (ops : List Instr) (s : Cpu) : (observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [observe, List.length_cons, ih]

def roundBound : Nat := 2 * (4 + program.length) + 9

theorem ProductSite.events_length (site : ProductSite) (s : Cpu) :
    (site.events s).length = 4 + program.length := by
  rw [ProductSite.events, List.length_append, public_length, multiply_length]
  have count : site.callCode.length = 4 := by cases site <;> decide +kernel
  rw [count]

theorem round_bound (s : Cpu) (bit : Bool) : (roundEvents s bit).length ≤ roundBound := by
  cases bit <;> simp only [roundEvents, beforeLatchEvents, Bool.false_eq_true, if_false, if_true,
    List.length_append, public_length, ProductSite.events_length, List.length_nil, Nat.add_zero, roundBound]
  all_goals
    have control : TestKind.round.code.length = 7 := by decide
    have latch : TestKind.round.latch.length = 2 := by decide
    rw [control, latch]
    omega

theorem loop_bound_for (e : ExponentWords) (n : Nat) (s : Cpu) : (loopEventsFor e n s).length ≤ n * roundBound := by
  induction n generalizing s with
  | zero => simp [loopEventsFor]
  | succ n ih =>
    rw [loopEventsFor, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add (round_bound _ _) (ih _) |>.trans (Nat.add_comm ..).le

abbrev loop_bound (n : Nat) (s : Cpu) : (loopEvents n s).length ≤ n * roundBound :=
  loop_bound_for inverseWords n s

def stepBound : Nat :=
  inverseSetup.length + powerFrame.length + basePrep.length + onePrep.length +
    (2 * TestKind.scan.code.length + TestKind.scan.latch.length) + 255 * roundBound +
    outputSetup.length + (returnCode 72#64 4).length + (returnCode 8#64 4).length

theorem serial_bound (s : Cpu) : (serialEvents s).length ≤ stepBound := by
  simp only [serialEvents, throughOutputEvents, powerFinishEvents, inverseFinishEvents, initEvents, bodyEvents,
    outputEvents, scanEvents, List.length_append, public_length, stepBound]
  have h := loop_bound 255 (roundStart s)
  omega

end Crypto.Kzg.FrInverse.X86_64
