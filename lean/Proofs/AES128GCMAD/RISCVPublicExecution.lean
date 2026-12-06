import Proofs.AES128GCMAD.RISCVPublicAuth
import Proofs.AES128GCMAD.RISCVExecution

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.AES128CTR.RISCV64 (observations public_fragment)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperOutputCapacity)
open Crypto.Reference (gcmAD_accept gcmAD_wrongTag)

private theorem decipher_setup_public {s t : CPU} (pc : s.pc = t.pc) :
    observations decipherArgs s = observations decipherArgs t := by
  have flow : PublicFlow [] s t := ⟨pc, by simp⟩
  exact (public_fragment (ops := decipherArgs) (selected := []) (by decide +kernel) flow).1

private theorem plaintext_header_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {ea eb s t : CPU} (left : DecipherResult a ea s) (right : DecipherResult b eb t) :
    observations plaintextHeaderOps s = observations plaintextHeaderOps t := by
  have work := work_public same left.work right.work
  have flow : PublicFlow [0#5, 21#5] s t := by
    refine ⟨left.returns.trans right.returns.symm, ?_⟩
    intro r known
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl
    · exact public_zero _ _
    · exact work.output
  exact (public_fragment (ops := plaintextHeaderOps) (selected := []) (by decide +kernel) flow).1

private theorem opening_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {ea eb : List (List Access)} (left : OpenTrace a ea) (right : OpenTrace b eb)
    (tagA : 16 ≤ a.sealed.bytes.size) (tagB : 16 ≤ b.sealed.bytes.size)
    (roomA : 24 + (a.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : 24 + (b.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity b.cpu).toNat)
    (acceptedA : matched a) (acceptedB : matched b) : ea = eb := by
  obtain ⟨_, _, _, _, _, checkedA, tagStateA, _, pathA, placeA, keysA, _, resultA, _, _, headerA, shapeA⟩ := left.stages
  obtain ⟨_, _, _, _, _, checkedB, tagStateB, _, pathB, placeB, keysB, _, resultB, _, _, headerB, shapeB⟩ := right.stages
  have leftPc := tagStateA.next
  have rightPc := tagStateB.next
  rw [if_pos acceptedA] at leftPc
  rw [if_pos acceptedB] at rightPc
  have tagEquality := checked_public same checkedA checkedB tagA tagB roomA roomB
  have setup := decipher_setup_public (leftPc.trans rightPc.symm)
  have decrypt := decipher_child_public same pathA pathB placeA placeB keysA keysB roomA roomB
  have written := plaintext_header_public same resultA resultB
  have returnPc := headerA.pc.trans ((congrArg (· + 12#64) (resultA.returns.trans resultB.returns.symm)).trans headerB.pc.symm)
  have returnStack := headerA.stack.trans (resultA.stack.trans (same.workspace.trans (headerB.stack.trans resultB.stack).symm))
  have back := public_return returnPc returnStack
  rw [shapeA, shapeB, tagEquality, setup, decrypt, written, back]

private theorem accepted_iff {base : Addr} (call : Invocation base)
    (tag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    matched call ↔ call.reference.1 = 0 := by
  by_cases accepted : matched call
  · have status : call.reference = (0, some (plaintextValue call)) := (gcmAD_accept _ _ _ _ _ tag room accepted).1
    simp [accepted, status]
  · have status : call.reference = (3, none) := gcmAD_wrongTag _ _ _ _ _ tag room accepted
    simp [accepted, status]

set_option maxRecDepth 12500 in
set_option maxHeartbeats 4300000 in
theorem invocation_trace_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {ea eb : List (List Access)} (left : InvocationTrace a ea) (right : InvocationTrace b eb) : ea = eb := by
  have lengthEq := same.inputCount
  have capacityEq := congrArg BitVec.toNat same.capacity
  cases left with
  | short shortA =>
    cases right with
    | short shortB =>
      have stateA := (short_native a shortA).2
      have stateB := (short_native b shortB).2
      rw [short_events_public a b same,
        public_return (stateA.pc.trans stateB.pc.symm) (stateA.stack.trans (same.workspace.trans stateB.stack.symm))]
    | small tagB _ => omega
    | wrong tagB _ _ _ _ => omega
    | openMessage tagB _ _ _ => omega
  | small tagA smallA =>
    cases right with
    | short shortB => omega
    | small tagB smallB =>
      have stateA := (small_native a tagA smallA).2
      have stateB := (small_native b tagB smallB).2
      rw [smallEvents, smallEvents, capacity_events_public a b same tagA tagB, capacityEq,
        capacity_tail_public a b same tagA tagB,
        public_return (stateA.pc.trans stateB.pc.symm) (stateA.stack.trans (same.workspace.trans stateB.stack.symm))]
    | wrong _ roomB _ _ _ => omega
    | openMessage _ roomB _ _ => omega
  | wrong tagA roomA invalidA stateA traceA =>
    cases right with
    | short shortB => omega
    | small _ smallB => omega
    | wrong tagB roomB invalidB stateB traceB =>
      have pcA := stateA.next
      have pcB := stateB.next
      rw [if_neg invalidA] at pcA
      rw [if_neg invalidB] at pcB
      rw [checked_public same traceA traceB tagA tagB roomA roomB,
        public_return (pcA.trans pcB.symm) (stateA.stack.trans (same.workspace.trans stateB.stack.symm))]
    | openMessage tagB roomB acceptedB _ =>
      exact False.elim (invalidA ((accepted_iff a tagA roomA).mpr
        (same.tagOutcome.mpr ((accepted_iff b tagB roomB).mp acceptedB))))
  | openMessage tagA roomA acceptedA traceA =>
    cases right with
    | short shortB => omega
    | small _ smallB => omega
    | wrong tagB roomB invalidB _ _ =>
      exact False.elim (invalidB ((accepted_iff b tagB roomB).mpr
        (same.tagOutcome.mp ((accepted_iff a tagA roomA).mp acceptedA))))
    | openMessage tagB roomB acceptedB traceB =>
      exact opening_public same traceA traceB tagA tagB roomA roomB acceptedA acceptedB

end Crypto.AES128GCMAD.RISCV64
