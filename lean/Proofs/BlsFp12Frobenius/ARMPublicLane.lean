import Proofs.BlsFp12Frobenius.ARMPublicAddresses
import Proofs.BlsFp12Frobenius.ARMPublicCopy

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (call_observation_public)

private theorem actual_copy_events {base : Word} (c : Invocation base)
    {s out : Arm64.State} {events : List InstructionObservation} (i : Fin 6)
    (trace : PrepareTrace base c.cpu s out i events) :
    decodedEvents copy (addressedLane s) =
      copyEvents (base + 72#64) (scratch c.cpu) (laneAddr (input c.cpu) i) (scratch c.cpu) 3 := by
  let loc := addressedLane s
  let lane := laneAddr (input c.cpu) i
  have ptr : source loc = lane := trace.indexed.inputLane
  have dest : target loc = scratch c.cpu := trace.indexed.temporary.trans trace.indexed.pointers.stack
  have srcValid : (fp2Region lane).Valid := lane_valid c.inputValid i
  have sourceLow : copiedRegion lane 6 = slice (fp2Region lane) 0 48 := by simp [copiedRegion, slice, fp2Region]
  have workLow : copiedRegion (scratch c.cpu) 6 = slice (work c.cpu) 0 48 := by
    rw [work_region]
    simp [copiedRegion, slice, fp2Region]
  have fs : (copiedRegion (source loc) 6).Valid := by
    rw [ptr, sourceLow]
    exact slice_valid _ 0 48 srcValid (by change 48 ≤ 96; decide) (by decide)
  have ft : (copiedRegion (target loc) 6).Valid := by
    rw [dest, workLow]
    exact slice_valid _ 0 48 (work_valid c) (by change 48 ≤ 96; decide) (by decide)
  have apart : (copiedRegion (target loc) 6).Disjoint (copiedRegion (source loc) 6) := by
    rw [dest, ptr, workLow, sourceLow]
    intro p pair
    apply c.stackInput p
    exact ⟨work_inside c p (slice_inside _ 0 48 (work_valid c) (by change 48 ≤ 96; decide) (by decide) p pair.1),
      lane_inside c.inputValid i p (slice_inside _ 0 48 srcValid (by change 48 ≤ 96; decide) (by decide) p pair.2)⟩
  have read (j : Fin 6) : loc.mem.canRead (source loc + BitVec.ofNat 64 (8*j.val)) 8 = true := by
    rw [ptr]; exact trace.copyRead j
  have write (j : Fin 6) : loc.mem.canWrite (target loc + BitVec.ofNat 64 (8*j.val)) 8 = true := by
    rw [dest]; exact trace.copyWrite j
  rw [copy_pairs]
  have exactEvents := copy_footprint loc fs ft apart read write 3 (by decide)
  rw [ptr, dest, show loc.sp = scratch c.cpu from trace.indexed.pointers.stack,
    show loc.pc = base + 72#64 from trace.indexed.pc] at exactEvents
  exact exactEvents

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem prepare_public {base : Word} (c d : Invocation base) {s t outS outT : Arm64.State} {a b}
    (i : Fin 6) (same : SamePublic c.cpu d.cpu)
    (stateS : ReadyLane base c.cpu s i) (stateT : ReadyLane base d.cpu t i)
    (left : PrepareTrace base c.cpu s outS i a) (right : PrepareTrace base d.cpu t outT i b) :
    a = b := by
  obtain ⟨u, replayS, exactS⟩ := left.replay
  obtain ⟨v, replayT, exactT⟩ := right.replay
  have neg : u = v := by
    apply neg_child_public _ _ _ _ _ replayS replayT
    · rw [left.operandsReady.pc, right.operandsReady.pc]
    · rw [left.childStack, right.childStack, same.scratch]
    · rw [left.operandsReady.dst, right.operandsReady.dst, same.scratch]
    · rw [left.operandsReady.src, right.operandsReady.src, same.input]
    · rw [left.childLink, right.childLink]
  have prep : decodedEvents readyNegate (copiedLane s) = decodedEvents readyNegate (copiedLane t) := by
    apply prepare_negate_public (left.copyPc.trans right.copyPc.symm)
    rw [left.copySp, right.copySp, same.scratch]
  have call := call_observation_public (BitVec.ofInt 64 (arm64NegateDelta - arm64NegateOffset))
    (left.callSite.trans right.callSite.symm) (by rw [left.callStack, right.callStack, same.scratch])
  rw [exactS, exactT, index_events i stateS.pointers stateS.pc left.reads,
    index_events i stateT.pointers stateT.pc right.reads, actual_copy_events c i left, actual_copy_events d i right,
    prep, neg, same.scratch, same.input]
  rw [show instructionObservation callNegate (negatePrepared s) = instructionObservation callNegate (negatePrepared t) from call]

end Crypto.BlsFp12Frobenius.ARM64
