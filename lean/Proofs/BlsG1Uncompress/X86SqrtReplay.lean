import Proofs.BlsG1Uncompress.X86SqrtChild

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpSqrt.X86_64 (chosen)
open Crypto.BlsFpSqrt.X86_64.Standard
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents)

private theorem sqrt_square_paths {fast : Bool} {outer : Val} {c d : Invocation fast (afterCubeTarget outer .sqrt)} {s t : Cpu}
    (same : SamePublic c d) (left : Powered c s) (right : Powered d t) :
    ∃ x y events, events.length ≤ 10000 ∧
      LinkedReplay (sqrtFamily fast outer) c.authority s events x ∧
      LinkedReplay (sqrtFamily fast outer) d.authority t events y ∧ Squared c x ∧ Squared d y := by
  let base := afterCubeTarget outer .sqrt
  let first := publicEvents squareArguments s ++ [callEvents fast 1 (execute squareArguments s)]
  have firstS : WrapperReplay fast base c.authority s first (squareEntry fast base s) := square_exact left
  have firstT : WrapperReplay fast base d.authority t first (squareEntry fast base t) := by
    unfold first
    rw [square_setup_public same left right]
    exact square_exact right
  cases fast with
  | false =>
    have codeS : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyAt false base) (squareEntry false base s) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.StandardCall.loaded] using square_image left
    have codeT : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyAt false base) (squareEntry false base t) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.StandardCall.loaded] using square_image right
    obtain ⟨x, eventsS, _, productS, resultS⟩ := square_run left
    obtain ⟨y, eventsT, _, productT, resultT⟩ := square_run right
    have shared := Crypto.BlsFpMul.X86_64.StandardCall.public_trace
      (squareInvocation left codeS).inputs (squareInvocation right codeT).inputs
      (square_child_public same left right)
    have sameEvents := productS.observes.trans (shared.trans productT.observes.symm)
    have count : (first ++ (eventsS ++ [])).length ≤ 10000 := by
      simp only [first, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
        Crypto.BlsFpPow.X86_64.observation_count, product_count productS]
      decide +kernel
    have productA := (baseline_product_path (base := outer) productS).weakenPermissions
      (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
    have productB := (baseline_product_path (base := outer) productT).weakenPermissions
      (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
    rw [← sameEvents] at productB
    refine ⟨x, y, first ++ (eventsS ++ []), count, ?_, ?_, square_done left codeS resultS, square_done right codeT resultT⟩
    · simpa only [List.append_nil] using ((sqrt_wrapper_replay firstS).sumLeft _).append productA
    · simpa only [List.append_nil] using ((sqrt_wrapper_replay firstT).sumLeft _).append productB
  | true =>
    have codeS : Crypto.BlsFpMul.X86_64.ADX.loaded (multiplyAt true base) (squareEntry true base s) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.ADX.loaded] using square_image left
    have codeT : Crypto.BlsFpMul.X86_64.ADX.loaded (multiplyAt true base) (squareEntry true base t) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.ADX.loaded] using square_image right
    obtain ⟨x, eventsS, _, productS, resultS⟩ := square_adx_run left
    obtain ⟨y, eventsT, _, productT, resultT⟩ := square_adx_run right
    have shared := Crypto.BlsFpMul.X86_64.ADX.public_trace
      (squareADXInvocation left codeS).inputs (squareADXInvocation right codeT).inputs
      (square_adx_child_public same left right)
    have sameEvents := productS.observes.trans (shared.trans productT.observes.symm)
    have count : (first ++ (eventsS ++ [])).length ≤ 10000 := by
      simp only [first, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
        Crypto.BlsFpPow.X86_64.observation_count, product_adx_count productS]
      decide +kernel
    have productA := (adx_product_path (base := outer) productS).weakenPermissions
      (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
    have productB := (adx_product_path (base := outer) productT).weakenPermissions
      (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
    rw [← sameEvents] at productB
    refine ⟨x, y, first ++ (eventsS ++ []), count, ?_, ?_, square_adx_done left codeS resultS, square_adx_done right codeT resultT⟩
    · simpa only [List.append_nil] using ((sqrt_wrapper_replay firstS).sumLeft _).append productA
    · simpa only [List.append_nil] using ((sqrt_wrapper_replay firstT).sumLeft _).append productB


private theorem sqrt_tail_paths {fast : Bool} {base : Val}
    {a b : Invocation fast (afterCubeTarget base .sqrt)} {s t : Cpu}
    (same : SamePublic a b) (left : Squared a s) (right : Squared b t) :
    ∃ x y events, events.length ≤ 1000 ∧
      LinkedReplay (sqrtFamily fast base) a.authority s events x ∧
      LinkedReplay (sqrtFamily fast base) b.authority t events y ∧ SerialResult a x ∧ SerialResult b y := by
  have decisionS := decision_exact left (squared_image left)
  have decisionT := decision_exact right (squared_image right)
  have readyS := ready_tail left decisionS.2
  have readyT := ready_tail right decisionT.2
  have codeS := decisionS.1.keeps_code (a.codeRights .sqrt) (squared_image left)
  have codeT := decisionT.1.keeps_code (b.codeRights .sqrt) (squared_image right)
  have pathA := sqrt_wrapper_replay (decisionS.1.append (tail_exact readyS codeS))
  have pathB := sqrt_wrapper_replay (decisionT.1.append (tail_exact readyT codeT))
  have matched : publicEvents decisionProgram s ++ publicEvents (tailProgram (accepted a.cpu)) (chosen s) =
      publicEvents decisionProgram t ++ publicEvents (tailProgram (accepted b.cpu)) (chosen t) := by
    rw [decision_public same left right, tail_public same readyS readyT]
  rw [← matched] at pathB
  refine ⟨_, _, _, ?_, pathA.sumLeft _, pathB.sumLeft _, serial_result readyS, serial_result readyT⟩
  simpa only [List.append_nil] using tail_count s (accepted a.cpu)

theorem paired_sqrt_child {fast : Bool} {base : Val}
    {a b : Invocation fast (afterCubeTarget base .sqrt)} (same : SamePublic a b) :
    ∃ x y events, events.length ≤ instructionBound ∧
      LinkedReplay (sqrtFamily fast base) a.authority a.cpu events x ∧
      LinkedReplay (sqrtFamily fast base) b.authority b.cpu events y ∧ SerialResult a x ∧ SerialResult b y := by
  let first := publicEvents entry a.cpu ++ [callEvents fast 0 (entered a.cpu)]
  have left : WrapperReplay fast (afterCubeTarget base .sqrt) a.authority a.cpu first (powerEntry a) :=
    prelude_exact a
  have right : WrapperReplay fast (afterCubeTarget base .sqrt) b.authority b.cpu first (powerEntry b) := by
    unfold first
    rw [front_public same]
    exact prelude_exact b
  obtain ⟨s, t, powEvents, powCount, pA, pB, valueA, valueB⟩ := power_paired same
  have powA := (linked_power (base := base) pA rfl).weakenPermissions
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
  have powB := (linked_power (base := base) pB rfl).weakenPermissions
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
  obtain ⟨xs, ys, squareEvents, squareCount, squareA, squareB, squaredA, squaredB⟩ :=
    sqrt_square_paths same (powered_value a pA valueA) (powered_value b pB valueB)
  obtain ⟨x, y, tailEvents, tailCount, tailA, tailB, resultA, resultB⟩ :=
    sqrt_tail_paths same squaredA squaredB
  refine ⟨x, y, first ++ (powEvents ++ (squareEvents ++ tailEvents)), ?_,
    ((sqrt_wrapper_replay left).sumLeft _).append (powA.append (squareA.append tailA)),
    ((sqrt_wrapper_replay right).sumLeft _).append (powB.append (squareB.append tailB)),
    resultA, resultB⟩
  have count : first.length = 13 := by
    unfold first
    rw [List.length_append, Crypto.BlsFpPow.X86_64.observation_count]
    change entry.length + 1 = 13
    decide +kernel
  simp only [List.length_append, count, instructionBound, powerBound] at *
  omega

end Crypto.BlsG1Uncompress.X86_64
