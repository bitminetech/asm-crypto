import Proofs.BlsFpSqrt.X86PublicCalls

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents)

structure AfterSquare {base : Val} {c : Invocation base} (s out : Cpu) (events : List Event) : Prop where
  path : Native c s events out
  value : Squared c s out
  code : loaded x86Instructions base out

private theorem product_count {base : Val} {auth : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (replay : Crypto.BlsFpMul.X86_64.Replay base auth s ops events t) : events.length = ops.length := by
  induction replay with
  | nil => rfl
  | step _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

theorem squares_paired {base : Val} {c d : Invocation base} {s t : Cpu} {before : List Event}
    (same : SamePublic c d) (left : AfterPower c s before) (right : AfterPower d t before) :
    ∃ x y events, events.length ≤ 1000 ∧ AfterSquare (c := c) s x events ∧ AfterSquare (c := d) t y events := by
  let first := publicEvents squareSetup s ++ [callEvents 1 (execute squareSetup s)]
  have firstS : WrapperReplay base c.authority s first (squareEntry base s) :=
    square_exact left.value (left.code .sqrt)
  have firstT : WrapperReplay base d.authority t first (squareEntry base t) := by
    unfold first
    rw [square_setup_public same left.value right.value]
    exact square_exact right.value (right.code .sqrt)
  have mulS := firstS.keeps_code (c.codeRights .multiply) (left.code .multiply)
  have mulT := firstT.keeps_code (d.codeRights .multiply) (right.code .multiply)
  obtain ⟨x, eventsS, productS, valueS⟩ := square_serial left.value mulS
  obtain ⟨y, eventsT, productT, valueT⟩ := square_serial right.value mulT
  have shared := Crypto.BlsFpMul.X86_64.public_trace
    (squareInvocation left.value mulS).inputs (squareInvocation right.value mulT).inputs
    (square_child_public same left.value right.value)
  have sameEvents := productS.observes.trans (shared.trans productT.observes.symm)
  have keptS := image_after_square c productS (firstS.keeps_code (c.codeRights .sqrt) (left.code .sqrt))
  have keptT := image_after_square d productT (firstT.keeps_code (d.codeRights .sqrt) (right.code .sqrt))
  have count : (first ++ (eventsS ++ [])).length ≤ 1000 := by
    simp only [first, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
      Crypto.BlsFpPow.X86_64.observation_count, product_count productS]
    decide +kernel
  refine ⟨x, y, first ++ (eventsS ++ []), count, ⟨?_, valueS, keptS⟩, ⟨?_, valueT, keptT⟩⟩
  · exact .wrapper firstS (.product (square_authority_parent left.value) (fun p h => square_child_exclusive left.value p h.2) productS (.done x))
  · rw [sameEvents]
    exact .wrapper firstT (.product (square_authority_parent right.value) (fun p h => square_child_exclusive right.value p h.2) productT (.done y))

end Crypto.BlsFpSqrt.X86_64
