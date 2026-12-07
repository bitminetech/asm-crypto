import Proofs.BlsG2Compress.ARMAffine

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length frameMem)

structure PrefixResult (base : Address) (origin out : State) : Prop where
  affine : AfterAffine base origin (afterHead origin) out
  context : Context base origin out
  platform : Platform origin out
  infinity : out.readReg64 .x21 = BitVec.ofNat 64
    (((Crypto.BlsFpNeg.ARM64.readWords (captured origin).mem (origin.readReg64 .x0 + 192#64)).orReduce |||
      (Crypto.BlsFpNeg.ARM64.readWords (captured origin).mem (origin.readReg64 .x0 + 240#64)).orReduce) == 0#64).toNat
  calleeSave : ∀ p, (savedArea origin).Contains p → out.mem.cells p = (frameMem origin 96#64).cells p
  outside : ∀ p, ¬(frame origin).Contains p → out.mem.cells p = origin.mem.cells p

private theorem prefix_result {base : Address} (c : Invocation base) {t : State} {events}
    (path : LinkedExecution (imageAt base) (afterHead c.cpu) events t)
    (affine : AfterAffine base c.cpu (afterHead c.cpu) t) : PrefixResult base c.cpu t := by
  have saved := head_effect c
  have childInside (p : Address) (held : (regionSlice (frame c.cpu) 0 1744).Contains p) :
      (frame c.cpu).Contains p := regionSlice_inside _ _ _ (frame_valid c) (by change 1744 ≤ 1856; decide) p held
  have newContext := (linked_head c).2.advance path
    (fun p held => affine.unchanged p (fun h => c.stackInput p ⟨held, childInside p h⟩))
    (fun p held => affine.unchanged p (fun h => c.noConstantWrite p (.inr (childInside p h)) held))
  have headPlatform : Platform c.cpu (afterHead c.cpu) :=
    Crypto.AES128CTR.ARM64.decoded_register_frame _ _ _ (by decide +kernel)
  refine ⟨affine, newContext, headPlatform.trans affine.platform, affine.infinity.trans saved.infinity, ?_, ?_⟩
  · intro p held
    have apart := Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by decide : 0+1744 ≤ 1760) (by change 1760+96 ≤ 1856; decide)
    rw [affine.unchanged p (fun hit => apart p ⟨hit, held⟩), saved.memory]
  · intro p outside
    rw [affine.unchanged p (fun hit => outside (childInside p hit)), saved.memory, ← (capture_facts c).memory]
    exact captured_outside c (fun h => outside (saved_inside c p h))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6800000 in
theorem prefix_pair {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ 35 + Crypto.BlsG2Affine.ARM64.instructionBound ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      PrefixResult base a.cpu outA ∧ PrefixResult base b.cpu outB := by
  have headA := head_effect a
  have headB := head_effect b
  obtain ⟨pathA, ctxA⟩ := linked_head a
  obtain ⟨pathB, ctxB⟩ := linked_head b
  obtain ⟨outA, outB, events, limit, middleA, middleB, valueA, valueB⟩ :=
    affine_pair a b headA.cursor headB.cursor ctxA ctxB same
  have sharedHead : decodedEvents entry a.cpu = decodedEvents entry b.cpu := by
    rw [head_trace a, head_trace b, same.stack, same.input]
  have sharedCall : invokeEvents .affine (afterHead a.cpu) = invokeEvents .affine (afterHead b.cpu) :=
    invoke_public .affine (headA.cursor.pc.trans headB.cursor.pc.symm)
      (by rw [headA.cursor.stack, headB.cursor.stack, same.stack])
  refine ⟨outA, outB, decodedEvents entry a.cpu ++ (invokeEvents .affine (afterHead a.cpu) ++ events),
    ?_, pathA.append middleA, ?_, prefix_result a middleA valueA, prefix_result b middleB valueB⟩
  · simp only [List.length_append, decodedEvents_length, invokeEvents, List.length_singleton]
    have entryLen : entry.length = 32 := by decide +kernel
    have setupLen : Callee.affine.arguments.length = 2 := by decide +kernel
    rw [entryLen, setupLen]
    omega
  · rw [sharedHead, sharedCall]
    exact pathB.append middleB

end Crypto.BlsG2Compress.ARM64
