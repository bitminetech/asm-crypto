import Proofs.BlsG2Uncompress.FieldValues

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFp2Add (Element)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.ChaCha20.ARM64 (execute)

structure LocalState (base : Address) (origin current : State) (off : Nat) : Prop where
  cursor : Cursor base origin current off
  context : Context base origin current
  saved : ∀ p, (saveArea origin).Contains p → current.mem.cells p = (frameMem origin 96#64).cells p
  frame : ∀ p, ¬(frame origin).Contains p → current.mem.cells p = origin.mem.cells p

structure Parsed (base : Address) (origin current : State) (x : Element) : Prop extends
    LocalState base origin current CallSite.square.start where
  value : (BlsFp6Neg.readFp2 current.mem (xArea origin).base).bytes = x
  valid : BlsG2Neg.ValidCoordinate x

theorem accept_low {base : Address} {origin s : State} (h : ThroughLow base origin s)
    {hi lo : FieldElement} (high : BlsFpFromBytes.reference (clearedEncoding origin) = some hi)
    (low : BlsFpFromBytes.reference (lowEncoding origin) = some lo) :
    ∃ out, LinkedExecution (imageAt base) s [statusObservation .parseLow base (workingStack origin) 0#64] out ∧
      Parsed base origin out ⟨lo, hi⟩ := by
  have status : s.readReg64 .x0 = 0#64 := by rw [h.status, BlsFpFromBytes.status, low]; rfl
  obtain ⟨test, cursor, keep⟩ := test_status .parseLow h.cursor h.context
  have ctx := h.context.advance test
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) keep)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) keep)
  rw [status_observation .parseLow h.cursor h.context, status] at test
  rw [status] at cursor
  refine ⟨_, test, ⟨⟨cursor, ctx, ?_, ?_⟩, ?_, ⟨parsed_valid low, parsed_valid high⟩⟩⟩
  · rw [keep]; exact h.saved
  · rw [keep]; exact h.frame
  · rw [keep]; exact h.value hi lo high low

theorem paired_parsed {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {hi lo : FieldElement} (high : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some hi)
    (low : BlsFpFromBytes.reference (lowEncoding a.cpu) = some lo) :
    ∃ sa sb events, events.length ≤ 38 + 2 * BlsFpFromBytes.StandardARM64.stepBound ∧
      LinkedExecution (imageAt base) a.cpu events sa ∧ LinkedExecution (imageAt base) b.cpu events sb ∧
      Parsed base a.cpu sa ⟨lo, hi⟩ ∧ Parsed base b.cpu sb ⟨lo, hi⟩ := by
  obtain ⟨s, t, front, n, pa, pb, ha, hb⟩ := paired_through_low a b same compressed finite high
  have highB : BlsFpFromBytes.reference (clearedEncoding b.cpu) = some hi := by
    simpa only [clearedEncoding, same.encoding] using high
  have lowB : BlsFpFromBytes.reference (lowEncoding b.cpu) = some lo := by
    simpa only [lowEncoding, same.encoding] using low
  obtain ⟨_, xa, sa⟩ := accept_low ha high low
  obtain ⟨_, xb, sb⟩ := accept_low hb highB lowB
  have stack : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
  rw [← stack] at xb
  refine ⟨_, _, _, ?_, pa.append xa, pb.append xb, sa, sb⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

#print axioms accept_low
#print axioms paired_parsed

end Crypto.BlsG2Uncompress.ARM64
