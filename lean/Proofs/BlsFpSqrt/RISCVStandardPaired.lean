import Proofs.BlsFpSqrt.RISCVStandardPublic

namespace Crypto.BlsFpSqrt.RISCV64.Standard
open Crypto.BlsFpSqrt.RISCV64 (chosen compareHead repetitions reject)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath public_path observations Replay execute)
open Crypto.Poly1305.RISCV64 (Op Replay.observations_eq)

private theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [observations, List.cons_append, ih, execute, List.foldl_cons]

theorem squares_paired {base : Addr} {c d : Invocation base} {s t : CPU}
    (known : SamePublic c d) (left : Powered c s) (right : Powered d t) :
    ∃ x y events, events.length ≤ 1000 ∧ AfterSquare c s x events ∧ AfterSquare d t y events := by
  obtain ⟨codeS, placeS⟩ := code_after c s left.frame .sqrt
  obtain ⟨codeT, placeT⟩ := code_after d t right.frame .sqrt
  obtain ⟨setupS, callS⟩ := square_replay left codeS (wrapper_rights c placeS)
  obtain ⟨setupT, callT⟩ := square_replay right codeT (wrapper_rights d placeT)
  have setup := (Replay.observations_eq callS).trans ((square_setup_public left right).trans (Replay.observations_eq callT).symm)
  obtain ⟨childCodeS, placeChildS⟩ := square_images left
  obtain ⟨childCodeT, placeChildT⟩ := square_images right
  obtain ⟨x, childS, mulS, valueS, _⟩ := square_serial left
  obtain ⟨y, childT, mulT, valueT, _⟩ := square_serial right
  have child := (Replay.observations_eq mulS).trans
    ((Crypto.BlsFpMul.RISCV64.StandardCall.public_trace (square_child_public known left right)).trans (Replay.observations_eq mulT).symm)
  have count : (setupS ++ (childS ++ [])).length ≤ 1000 := by
    simp only [List.length_append, List.length_nil, Nat.add_zero, callS.event_count, mulS.event_count]
    decide +kernel
  refine ⟨x, y, setupS ++ (childS ++ []), count, ?_, ?_⟩
  · exact ⟨.block .sqrt codeS placeS callS (.block .multiply childCodeS placeChildS mulS (.done x)), valueS,
      fun r h => (product_platform mulS r h).trans (square_platform callS r h)⟩
  · rw [setup, child]
    exact ⟨.block .sqrt codeT placeT callT (.block .multiply childCodeT placeChildT mulT (.done y)), valueT,
      fun r h => (product_platform mulT r h).trans (square_platform callT r h)⟩

private theorem compare_public {base : Addr} {c d : Invocation base} {s t x y : CPU}
    (known : SamePublic c d) (left : Squared c s x) (right : Squared d t y) :
    observations decisionProgram x = observations decisionProgram y := by
  have flow : PublicFlow [0#5, 2#5, 18#5] x y := by
    refine ⟨left.pc.trans right.pc.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [left.stack, right.stack, candidate_address, candidate_address, known.stack]
    · rw [left.input, right.input, known.input]
  let scanOps := compareHead ++ repetitions 6
  have checked : (publicPath scanOps [0#5, 2#5, 18#5]).isSome = true := by decide +kernel
  obtain ⟨_, works⟩ := Option.isSome_iff_exists.mp checked
  have same := public_path works flow
  have program : decisionProgram = scanOps ++ [reject] := (List.append_assoc _ _ _).symm
  rw [program, observations_append scanOps [reject] x, observations_append scanOps [reject] y, same.1]
  have last (s : CPU) : observations [reject] s = [[.fetch s.pc 4]] := rfl
  rw [last, last, same.2.pc]

private theorem tail_public {base : Addr} {c d : Invocation base} {s t : CPU}
    (known : SamePublic c d) (left : AtTail c s) (right : AtTail d t) :
    observations (tailProgram (accepted c.cpu)) s = observations (tailProgram (accepted d.cpu)) t := by
  have flow : PublicFlow [0#5, 2#5, 9#5] s t := by
    refine ⟨by rw [left.pc, right.pc, known.status], ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [left.stack, right.stack, candidate_address, candidate_address, known.stack]
    · rw [left.destination, right.destination, known.output]
  rw [← known.status]
  let ok := accepted c.cpu
  let before := (tailProgram ok).dropLast
  let ret := wrapped (.scalar ⟨.ret, 2⟩)
  have checked : (publicPath before [0#5, 2#5, 9#5]).isSome = true := by
    change (publicPath (tailProgram ok).dropLast [0#5, 2#5, 9#5]).isSome = true
    cases ok <;> decide +kernel
  have shape : tailProgram ok = before ++ [ret] := by
    change tailProgram ok = (tailProgram ok).dropLast ++ [ret]
    cases ok <;> decide +kernel
  obtain ⟨_, valid⟩ := Option.isSome_iff_exists.mp checked
  have trace := public_path valid flow
  rw [show tailProgram (accepted c.cpu) = before ++ [ret] from shape,
    observations_append before [ret] s, observations_append before [ret] t, trace.1]
  have last (u : CPU) : observations [ret] u = [[.fetch u.pc 2]] := rfl
  rw [last, last, trace.2.pc]

private theorem suffix_count (ok : Bool) : decisionProgram.length + (tailProgram ok).length ≤ 1000 := by
  cases ok <;> decide +kernel

private theorem complete_tail {base : Addr} {c : Invocation base} {s : CPU} {front back : List (List Access)}
    (code : Crypto.Poly1305.RISCV64.loaded riscvInstructions base s)
    (placement : Crypto.RISCV64.SailPort.ChunkCodePlacement riscvInstructions base s.mem)
    (decision : Replay riscvInstructions base s decisionProgram front (chosen s))
    (tail : Replay riscvInstructions base (chosen s) (tailProgram (accepted c.cpu)) back
      (finalState (chosen s) (accepted c.cpu))) (ready : AtTail c (chosen s)) :
    AfterTail c s (finalState (chosen s) (accepted c.cpu)) ((front ++ back) ++ []) :=
  ⟨.block .sqrt code placement (decision.append tail) (.done _), serial_result ready,
    fun r h => (tail_platform _ tail r h).trans (decision_platform decision r h)⟩

private def tailEvents {base : Addr} (c : Invocation base) (s : CPU) : List (List Access) :=
  (observations decisionProgram s ++ observations (tailProgram (accepted c.cpu)) (chosen s)) ++ []

private theorem joined_count (a b : List Op) (s t : CPU) :
    ((observations a s ++ observations b t) ++ []).length = a.length + b.length := by
  have count (program : List Op) (u : CPU) : (observations program u).length = program.length := by
    induction program generalizing u with
    | nil => rfl
    | cons op tail ih => simp only [observations, List.length_cons, ih]
  simp only [List.length_append, List.length_nil, Nat.add_zero, count]

private theorem tailEvents_count {base : Addr} (c : Invocation base) (s : CPU) :
    (tailEvents c s).length ≤ 1000 :=
  calc
    _ = decisionProgram.length + (tailProgram (accepted c.cpu)).length :=
      joined_count decisionProgram (tailProgram (accepted c.cpu)) s (chosen s)
    _ ≤ _ := suffix_count (accepted c.cpu)

private theorem tail_certificate {base : Addr} {c : Invocation base} {s t : CPU} (known : Squared c s t) :
    AfterTail c t (finalState (chosen t) (accepted c.cpu)) (tailEvents c t) := by
  obtain ⟨start, place⟩ := code_after c t known.frame .sqrt
  have rights := wrapper_rights c place
  obtain ⟨before, decision⟩ := decision_replay known start rights
  have ready := ready_tail known
  obtain ⟨rest, grant⟩ := decision.keeps_code start rights
  obtain ⟨after, retired⟩ := tail_replay ready rest grant
  have derived := complete_tail start place decision retired ready
  have first : before = observations decisionProgram t := decision.observations_eq
  have second : after = observations (tailProgram (accepted c.cpu)) (chosen t) := retired.observations_eq
  rw [first, second] at derived
  exact derived

private theorem tail_events_public {base : Addr} {c d : Invocation base} {s t x y : CPU}
    (known : SamePublic c d) (left : Squared c s x) (right : Squared d t y) :
    tailEvents c x = tailEvents d y := by
  unfold tailEvents
  rw [compare_public known left right, tail_public known (ready_tail left) (ready_tail right)]

theorem tails_paired {base : Addr} {c d : Invocation base} {s t x y : CPU}
    (known : SamePublic c d) (left : Squared c s x) (right : Squared d t y) :
    ∃ outS outT events, events.length ≤ 1000 ∧ AfterTail c x outS events ∧ AfterTail d y outT events := by
  refine ⟨finalState (chosen x) (accepted c.cpu), finalState (chosen y) (accepted d.cpu),
    tailEvents c x, tailEvents_count c x, tail_certificate left, ?_⟩
  rw [tail_events_public known left right]
  exact tail_certificate right

def instructionBound : Nat := Crypto.BlsFpPow.RISCV64.Standard.instructionBound + 2030

theorem paired {base : Addr} {c d : Invocation base} (known : SamePublic c d) :
    ∃ x y events, events.length ≤ instructionBound ∧ Native base c.cpu events x ∧ Native base d.cpu events y ∧
      SerialResult c x ∧ SerialResult d y ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → x.reg r = c.cpu.reg r) ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → y.reg r = d.cpu.reg r) := by
  obtain ⟨s, t, early, sizeA, p, q⟩ := powers_paired known
  obtain ⟨x, y, middle, sizeB, left, right⟩ := squares_paired known p.value q.value
  obtain ⟨outS, outT, last, sizeC, finishS, finishT⟩ := tails_paired known left.value right.value
  refine ⟨outS, outT, early ++ (middle ++ last), ?_,
    p.path.append (left.path.append finishS.path), q.path.append (right.path.append finishT.path),
    finishS.value, finishT.value, fun r h => (finishS.platform r h).trans ((left.platform r h).trans (p.platform r h)),
    fun r h => (finishT.platform r h).trans ((right.platform r h).trans (q.platform r h))⟩
  simp only [List.length_append, instructionBound]
  omega

end Crypto.BlsFpSqrt.RISCV64.Standard
