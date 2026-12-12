import Proofs.KzgFrPow.ARMPublicEntry

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted run_append)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment)
open Crypto.HMACSHA256.ARM64 (restoreCode restore_code_events)
open Crypto.Kzg.FrInverse.ARM64 (copyPair four_effect copy_trace_eq)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)
open Crypto.X25519.Mul.ARM64 (movz)

private def publishResult := finish.take 7

private def releaseStack : Instr := .addSubImm .W64 .ADD .sp .sp 96 false

private theorem finish_parts : finish = (publishResult ++ [releaseStack]) ++ restoreCode 96#64 := by decide +kernel

private theorem publish_return (s : State) :
    runDecoded (publishResult ++ [releaseStack]) s = released (copiedResult s) := by
  have parts : publishResult ++ [releaseStack] = resultCursors ++ (Crypto.Kzg.FrInverse.ARM64.copyPair ++
      Crypto.Kzg.FrInverse.ARM64.copyPair) ++ releaseLocals := by decide +kernel
  rw [parts, run_append, run_append, result_cursors_effect]
  change runDecoded releaseLocals (copiedResult s) = _
  exact release_effect _

private theorem exit_replay {base : Word} {c : Invocation base} (whole : WholeBody c) :
    ∃ events, Replay (imageAt base .power) (bodyEnd c.cpu) finish events (powerResult c.cpu) := by
  have result := c.execute
  exact fragment_replay finish_fetched whole.pc whole.state.code result.running

private theorem restore_public {image : Program} {entryS entryT s t : State} {a b : List InstructionObservation}
    (left : Replay image s (restoreCode 96#64) a (runDecoded (restoreCode 96#64) s))
    (right : Replay image t (restoreCode 96#64) b (runDecoded (restoreCode 96#64) t))
    (rs : Restoration entryS s) (rt : Restoration entryT t)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (link : entryS.readReg64 .lr = entryT.readReg64 .lr) : a = b := by
  have savedS : s.mem.read64 (s.sp + 8#64) = entryS.readReg64 .lr := rs.preserved 1
  have savedT : t.mem.read64 (t.sp + 8#64) = entryT.readReg64 .lr := rt.preserved 1
  rw [left.decoded_events, right.decoded_events, restore_code_events _ _ rs.aligned rs.readable,
    restore_code_events _ _ rt.aligned rt.readable, savedS, savedT, stack, pc, link]

theorem paired_finish {base : Word} (a b : Invocation base) (pub : PublicCall a.cpu b.cpu) :
    ∃ events, events.length = 15 ∧
      LinkedExecution (imageAt base) (bodyEnd a.cpu) events (powerResult a.cpu) ∧
      LinkedExecution (imageAt base) (bodyEnd b.cpu) events (powerResult b.cpu) := by
  obtain ⟨leftBody⟩ := a.body
  obtain ⟨rightBody⟩ := b.body
  obtain ⟨lhs, left⟩ := exit_replay leftBody
  obtain ⟨rhs, right⟩ := exit_replay rightBody
  have stack := leftBody.sp.trans ((congrArg (· - 192#64) pub.stack).trans rightBody.sp.symm)
  have pc := leftBody.pc.trans rightBody.pc.symm
  have target := leftBody.dest.trans (pub.resultPointer.trans rightBody.dest.symm)
  have same : lhs = rhs := by
    rw [finish_parts] at left right
    obtain ⟨preS, tailS, allS, firstS, lastS⟩ := split_replay (publishResult ++ [releaseStack]) _ left
    obtain ⟨preT, tailT, allT, firstT, lastT⟩ := split_replay (publishResult ++ [releaseStack]) _ right
    obtain ⟨copyS, freeS, preEqS, firstCopyS, freeRunS⟩ := split_replay publishResult [releaseStack] firstS
    obtain ⟨copyT, freeT, preEqT, firstCopyT, freeRunT⟩ := split_replay publishResult [releaseStack] firstT
    let preReleaseS := runDecoded publishResult (bodyEnd a.cpu)
    let preReleaseT := runDecoded publishResult (bodyEnd b.cpu)
    have known : PublicRegisters [19#5] (bodyEnd a.cpu) (bodyEnd b.cpu) := by
      refine ⟨pc, stack, ?_⟩
      intro r h
      simp only [List.mem_singleton] at h
      subst r
      exact target
    have publishSplit : publishResult = resultCursors ++ ((copyPair ++ copyPair) ++ [movz .x0 0]) := by decide +kernel
    rw [publishSplit] at firstCopyS firstCopyT
    obtain ⟨locateS, storeS, copyEqS, locateRunS, storeRunS⟩ := split_replay resultCursors _ firstCopyS
    obtain ⟨locateT, storeT, copyEqT, locateRunT, storeRunT⟩ := split_replay resultCursors _ firstCopyT
    have located := replay_public locateRunS locateRunT known (by intro h; contradiction) (by decide +kernel)
    rw [result_cursors_effect] at storeRunS storeRunT
    obtain ⟨movesS, zeroS, moveEqS, movesRunS, zeroRunS⟩ := split_replay (copyPair ++ copyPair) _ storeRunS
    obtain ⟨movesT, zeroT, moveEqT, movesRunT, zeroRunT⟩ := split_replay (copyPair ++ copyPair) _ storeRunT
    have pointers : PublicRegisters [11#5, 12#5] (resultPointers (bodyEnd a.cpu)) (resultPointers (bodyEnd b.cpu)) := by
      refine ⟨congrArg (· + 8#64) pc, stack, ?_⟩
      intro r h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact stack
      · exact target
    have reading {s : State} {e : ExponentWords} (r : RoundState base e s) :
        ReadBlock (resultPointers s).mem ((resultPointers s).readReg64 .x11) := by
      change ReadBlock s.mem s.sp
      simpa only [slot, activeScratch, Crypto.HMACSHA256.regionSlice, BitVec.add_zero] using r.memory.readable 0 (by decide)
    have moveS := four_effect (resultPointers (bodyEnd a.cpu)) leftBody.outputGrant.fromValid leftBody.outputGrant.toValid
      leftBody.outputGrant.apart (reading leftBody.state) leftBody.outputGrant.write
    have moveT := four_effect (resultPointers (bodyEnd b.cpu)) rightBody.outputGrant.fromValid rightBody.outputGrant.toValid
      rightBody.outputGrant.apart (reading rightBody.state) rightBody.outputGrant.write
    have stored := copy_trace_eq movesRunS movesRunT (reading leftBody.state) (reading rightBody.state)
      leftBody.outputGrant.write rightBody.outputGrant.write pointers
    have afterMove : PublicRegisters [] (copiedResult (bodyEnd a.cpu)) (copiedResult (bodyEnd b.cpu)) :=
      ⟨moveS.2.2.1.trans ((congrArg (· + 16#64) pointers.pc).trans moveT.2.2.1.symm),
        moveS.2.1.trans (stack.trans moveT.2.1.symm), fun _ h => (List.not_mem_nil h).elim⟩
    have zeroFlags : Crypto.AES128CTR.ARM64.needsFlags [movz .x0 0] = false := by decide +kernel
    have zeroSafe : checkPublicFragment [] [movz .x0 0] = true := by decide +kernel
    have zeroed := replay_public zeroRunS zeroRunT afterMove
      (by simp only [zeroFlags, Bool.false_eq_true, false_implies]) zeroSafe
    have beforeFree : PublicRegisters [] preReleaseS preReleaseT := by
      dsimp only [preReleaseS, preReleaseT]
      rw [publishSplit]
      exact zeroed.2
    have beforeEq : copyS = copyT := by
      rw [copyEqS, copyEqT, moveEqS, moveEqT, located.1, stored, zeroed.1]
    have advance : instructionObservation releaseStack preReleaseS = instructionObservation releaseStack preReleaseT :=
      sp_immediate_observation_eq .ADD 96 false _ _ beforeFree.pc beforeFree.stack
    have sameFree : freeS = freeT := by
      rw [freeRunS.decoded_events, freeRunT.decoded_events]
      exact congrArg (fun e => [e]) advance
    have lastPC : (runDecoded (publishResult ++ [releaseStack]) (bodyEnd a.cpu)).pc =
        (runDecoded (publishResult ++ [releaseStack]) (bodyEnd b.cpu)).pc := by
      rw [run_append, run_append]
      exact congrArg InstructionObservation.nextPC advance
    have lastSP : (runDecoded (publishResult ++ [releaseStack]) (bodyEnd a.cpu)).sp =
        (runDecoded (publishResult ++ [releaseStack]) (bodyEnd b.cpu)).sp := by
      rw [run_append, run_append]
      exact congrArg InstructionObservation.nextSP advance
    have restoreS : Restoration a.cpu (runDecoded (publishResult ++ [releaseStack]) (bodyEnd a.cpu)) :=
      (publish_return _).symm ▸ leftBody.restoration
    have restoreT : Restoration b.cpu (runDecoded (publishResult ++ [releaseStack]) (bodyEnd b.cpu)) :=
      (publish_return _).symm ▸ rightBody.restoration
    have lastEq := restore_public lastS lastT restoreS restoreT lastPC lastSP pub.returnAddress
    rw [allS, allT, preEqS, preEqT, beforeEq, sameFree, lastEq]
  exact ⟨lhs, left.event_count, replay_linked (routine := Image.power) left
    (checkStraightLine_permitted finish_fetched), same.symm ▸ replay_linked (routine := Image.power) right
      (checkStraightLine_permitted finish_fetched)⟩

end Crypto.Kzg.FrPow.ARM64
