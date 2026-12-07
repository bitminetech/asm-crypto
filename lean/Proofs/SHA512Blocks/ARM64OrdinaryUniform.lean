import Proofs.SHA512Blocks.ARM64OrdinaryUpdateBlocksTrace
import Proofs.SHA512Blocks.ARM64OrdinaryUpdateTailTrace
import Proofs.SHA512Blocks.ARM64OrdinaryFinalizeTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Block.ARM64 (SeedRoutine)

set_option maxRecDepth 8192 in
private theorem ordinaryToFinal_trace {base : Word} (a b : Invocation base) (same : a.PubliclyAgrees b)
    {events} (inputA : LinkedReplay a.view events a.updatedState) (inputB : LinkedReplay b.view events b.updatedState) :
    ∃ events, LinkedReplay a.updatedState events a.finalEntryState ∧ LinkedReplay b.updatedState events b.finalEntryState ∧ events.length ≤ 16 := by
  have pc (c : Invocation base) : c.updatedState.pc = base + 60#64 :=
    (ordinaryUpdate_replays c).2.returns.trans (ordinaryUpdateLink c)
  have stack (c : Invocation base) : c.updatedState.sp = c.view.sp - 304#64 :=
    (ordinaryUpdate_replays c).2.stack.trans (ordinaryUpdateStage c).stack
  have live (c : Invocation base) : c.updatedState.status = .Running :=
    (ordinaryUpdate_replays c).2.status.trans (ordinaryUpdateStage c).running
  have argsLive (c : Invocation base) : (arbitraryFinalSite c.view c.lengthWord).status = .Running :=
    (argumentViews c.updatedState).2.2.trans (live c)
  have atCall (c : Invocation base) : (arbitraryFinalSite c.view c.lengthWord).pc = base + 68#64 :=
    stepPosition _ _ _ (argumentViews c.updatedState).2.1 (pc c)
  have codeA := inputA.keepsCode (callerCode a)
  have codeB := inputB.keepsCode (callerCode b)
  have stackAgrees := (stack a).trans ((congrArg (· - 304#64) same.stack).trans (stack b).symm)
  obtain ⟨es, argsA, argsB, sp, argsCount⟩ := publicArgs_trace wrapper_final_args (by decide +kernel) (by decide +kernel)
    (pc a) (pc b) codeA codeB (argsLive a) (argsLive b) stackAgrees
  obtain ⟨fs, callA, callB, callCount⟩ := publicCall_trace wrapper_calls.2.2 (by decide) (atCall a) (atCall b)
    (argsA.keepsCode codeA) (argsB.keepsCode codeB) (argsLive a) (argsLive b) sp
  refine ⟨es ++ fs, argsA.append callA, argsB.append callB, ?_⟩
  simp only [List.length_append, argsCount, callCount]
  decide +kernel

set_option maxRecDepth 8192 in
theorem ordinaryWrapper_uniform {base : Word} (a b : Invocation base) (same : a.PubliclyAgrees b) :
    ∃ events, LinkedReplay a.view events a.out ∧ LinkedReplay b.view events b.out ∧
      events.length ≤ 16000 * (a.message.bytes.size / 128) + 35200 := by
  obtain ⟨es, beginA, beginB, beginBound⟩ := ordinaryThroughUpdateEntry_trace a b same.stack
  obtain ⟨fs, preA, preB, preBound⟩ := ordinaryUpdatePrelude_trace a b same
  obtain ⟨gs, coreA, coreB, coreBound⟩ := ordinaryUpdateBlocks_trace a b same
  obtain ⟨hs, tailA, tailB, tailBound⟩ := ordinaryUpdateTail_trace a b same
  have passedA := ((beginA.append preA).append coreA).append tailA
  have passedB := ((beginB.append preB).append coreB).append tailB
  obtain ⟨is, toFinalA, toFinalB, toFinalBound⟩ := ordinaryToFinal_trace a b same passedA passedB
  obtain ⟨js, finalA, finalB, finalBound⟩ := ordinaryFinalize_trace a b same.length same.stack same.output
  have first := (passedA.append toFinalA).append finalA
  have second := (passedB.append toFinalB).append finalB
  have frame (c : Invocation base) :=
    (final_replays c.finalEntryState (ordinaryFinalPlacement c) (ordinaryFinalSite c).pc
      (ordinaryFinalSite c).text (ordinaryFinalSite c).running).2
  have pc (c : Invocation base) : (arbitraryFinalized c.view c.lengthWord).pc = base + 72#64 :=
    (frame c).returns.trans (ordinaryFinalSite c).link
  have live (c : Invocation base) : (arbitraryFinalized c.view c.lengthWord).status = .Running :=
    (frame c).status.trans (ordinaryFinalSite c).running
  obtain ⟨ks, restoreA, restoreB, restoreBound⟩ := restore_trace_at .wrapper wrapper_status wrapper_restore
    (ordinaryWrapperReturn a) (ordinaryWrapperReturn b) (pc a) (pc b) (first.keepsCode (callerCode a))
    (second.keepsCode (callerCode b)) (live a) (live b) same.stack same.returnPC
  refine ⟨_, first.append restoreA, second.append restoreB, ?_⟩
  simp only [List.length_append]
  omega

end Crypto.SHA512Blocks.ARM64.Caller
