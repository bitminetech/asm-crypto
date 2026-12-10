import Proofs.BlsFpSqrt.ARMStandardResult
import Proofs.BlsFpSqrt.ARMStandardPublicCore
import Proofs.BlsFpSqrt.ARMTraceReplay
import Proofs.BlsG1Neg.ARM64Trace

namespace Crypto.BlsFpSqrt.ARM64.Standard

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFpSqrt.ARM64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public needsFlags)
open Crypto.BlsG1Neg.ARM64 (pairCode)
open Crypto.HMACSHA256.ARM64 (restoreCode)

def branchTail (ok : Bool) : List Instr := if ok then success else failure

set_option maxHeartbeats 2000000 in
theorem tail_detailed {base : Address} {c : Invocation base} {s : State}
    (output : BodyResult c s) {trace : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) c.cpu trace s) :
    ∃ events, Replay (imageAt base .sqrt) s (branchTail (accepted c.cpu)) events (resultState s (accepted c.cpu)) ∧
      LinkedExecution (imageAt base) s events (resultState s (accepted c.cpu)) := by
  let ok := accepted c.cpu
  have released := readable_saved output walk
  cases state : ok
  · have effect := failed_path s released
    have active : (runDecoded failure s).status = .Running := by rw [effect, final_running]; exact output.live
    have site : s.pc = base + BitVec.ofNat 64 232 := by simpa [show accepted c.cpu = ok from rfl, state] using output.pc
    obtain ⟨events, seen, followed⟩ := wrapper_fragment fragments_checked.2.2.2.2
      site (walk.keeps_code (c.loaded .sqrt)) active
    rw [effect] at seen followed
    have selected : accepted c.cpu = false := state
    rw [selected]
    exact ⟨events, seen, followed⟩
  · obtain ⟨src, dst, apart⟩ := copy_windows output
    have effect := successful_path s (copy_grants output state walk) (success_grants s released src dst apart)
    have active : (runDecoded success s).status = .Running := by rw [effect, final_running]; exact output.live
    have site : s.pc = base + BitVec.ofNat 64 164 := by simpa [show accepted c.cpu = ok from rfl, state] using output.pc
    obtain ⟨events, seen, followed⟩ := wrapper_fragment fragments_checked.2.2.2.1
      site (walk.keeps_code (c.loaded .sqrt)) active
    rw [effect] at seen followed
    have selected : accepted c.cpu = true := state
    rw [selected]
    exact ⟨events, seen, followed⟩

open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameReturnEvents restore_code_events)
open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries series_events replay_observes)

private theorem copy_ready (s : State)
    (g : WordGrants s.mem s.sp (s.readReg64 .x19) 6) :
    decodedEvents (copySetup ++ pairCode 3) s =
      Crypto.BlsG1Neg.ARM64.nextEvents s.pc s.sp ++
        pairEventsSeries 3 (s.pc + 8#64) s.sp s.sp (s.readReg64 .x19) := by
  have ⟨src, dst, mem, sp⟩ := copy_start s
  have permits : WordGrants (copyStart s).mem ((copyStart s).readReg64 .x11)
      ((copyStart s).readReg64 .x12) 6 := by rwa [src, dst, mem]
  have pc : (copyStart s).pc = s.pc + 8#64 := by
    simp [copyStart, copySetup, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, addWithCarry64_add, BitVec.add_assoc]
  rw [decodedEvents_append, show runDecoded copySetup s = copyStart s from rfl,
    series_events 3 _ permits, src, dst, sp, pc]
  simp [copySetup, decodedEvents, Crypto.BlsG1Neg.ARM64.nextEvents, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, addWithCarry64_add, BitVec.add_assoc]

private theorem cleanup_trace (s : State) (code : BitVec 16) (g : ReturnGrants s) :
    decodedEvents ([setStatus code] ++ cleanup) s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp + 96#64, []⟩] ++
      frameReturnEvents (s.pc + 8#64) (s.sp + 96#64) 96#64 ((epilogue (reported s code)).pc) := by
  rw [decodedEvents_append, status_effect, cleanup, decodedEvents_append, release_effect]
  have aligned : (released (reported s code)).spAligned = true := by
    change ((s.sp + 96#64) &&& 15#64 == 0#64) = true
    simp [g.aligned]
  have readable : ∀ i : Fin 12, (released (reported s code)).mem.canRead
      ((released (reported s code)).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := g.read
  rw [restore_code_events _ _ aligned readable]
  simp [released, reported, State.writeReg64, State.setPC,
    epilogue, Crypto.HMACSHA256.ARM64.restoreState, decodedEvents, setStatus,
    instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.advancePC, addWithCarry64_add, BitVec.add_assoc]

set_option maxHeartbeats 3000000 in
theorem tail_pair {base : Address} {c d : Invocation base} {s t : State} {front : List InstructionObservation}
    (same : SamePublic c d) (resultS : BodyResult c s) (resultT : BodyResult d t)
    (walkS : LinkedExecution (imageAt base) c.cpu front s) (walkT : LinkedExecution (imageAt base) d.cpu front t) :
    ∃ trace, trace.length ≤ 17 ∧
      LinkedExecution (imageAt base) s trace (resultState s (accepted c.cpu)) ∧
      LinkedExecution (imageAt base) t trace (resultState t (accepted d.cpu)) := by
  obtain ⟨a, first, left⟩ := tail_detailed resultS walkS
  obtain ⟨b, second, right⟩ := tail_detailed resultT walkT
  have count := first.event_count
  have equalPC : s.pc = t.pc := by rw [resultS.pc, resultT.pc, same.status]
  have stack := resultS.stack.trans ((congrArg (· - 192#64) same.stack).trans resultT.stack.symm)
  have dst := resultS.destination.trans (same.output.trans resultT.destination.symm)
  have tailPC : (resultState s (accepted c.cpu)).pc = (resultState t (accepted d.cpu)).pc :=
    (serial_result resultS).pc.trans (same.link.trans (serial_result resultT).pc.symm)
  have stateT : accepted d.cpu = accepted c.cpu := same.status.symm
  have equalTrace : a = b := by
    rw [replay_observes first, replay_observes second, stateT]
    cases state : accepted c.cpu
    · rw [state, stateT, state] at tailPC
      change decodedEvents failure s = decodedEvents failure t
      rw [return_shape.2, cleanup_trace _ _ (readable_saved resultS walkS),
        cleanup_trace _ _ (readable_saved resultT walkT)]
      change (epilogue (reported s 10)).pc = (epilogue (reported t 10)).pc at tailPC
      rw [equalPC, stack, tailPC]
    · rw [state, stateT, state] at tailPC
      change decodedEvents success s = decodedEvents success t
      have shape : success = (copySetup ++ pairCode 3) ++ ([setStatus 0] ++ cleanup) := by
        rw [return_shape.1, List.append_assoc]
      have gS := copy_grants resultS state walkS
      have gT := copy_grants resultT (stateT.trans state) walkT
      obtain ⟨srcS, dstS, apartS⟩ := copy_windows resultS
      obtain ⟨srcT, dstT, apartT⟩ := copy_windows resultT
      rw [shape, decodedEvents_append (copySetup ++ pairCode 3) _ s,
        decodedEvents_append (copySetup ++ pairCode 3) _ t, copy_ready _ gS, copy_ready _ gT,
        copy_effect _ gS, copy_effect _ gT, cleanup_trace _ _ (success_grants s (readable_saved resultS walkS) srcS dstS apartS),
        cleanup_trace _ _ (success_grants t (readable_saved resultT walkT) srcT dstT apartT)]
      have afterCopy (s : State) : (copied s).pc = s.pc + 32#64 := by
        simp [copied, Crypto.BlsG1Neg.ARM64.copiedPairs, Crypto.BlsG1Neg.ARM64.copyPairState,
          copyStart, copySetup, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
          Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64, addWithCarry64_add,
          Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.writeReg, Arm64.State.writeReg64,
          Arm64.State.setMem, BitVec.add_assoc]
      change (epilogue (reported (copied s) 0)).pc = (epilogue (reported (copied t) 0)).pc at tailPC
      rw [afterCopy, afterCopy, copy_stack, copy_stack, equalPC, stack, dst, tailPC]
  refine ⟨a, ?_, left, equalTrace.symm ▸ right⟩
  rw [count]
  cases accepted c.cpu <;> decide +kernel

end Crypto.BlsFpSqrt.ARM64.Standard
