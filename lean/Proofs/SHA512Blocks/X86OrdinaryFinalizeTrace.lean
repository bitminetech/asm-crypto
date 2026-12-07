import Proofs.SHA512Blocks.X86OrdinaryTailTrace

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (entry final)
open Crypto.Ed25519.PublicKey.X86_64 (callerEnter_tracePublic)

theorem finalFetch (base : Val) :
    ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode final (base + 496#64) v =
      routineFetch base .final v := fun _ => rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem ordinaryFinalizeMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS)
        (arbitraryUpdated s (ordinaryLength m)) events (finalSaved (arbitraryFinalEntry s (ordinaryLength m))) ∧
      LinkedReplay base (logicalAuthority base t n extentT)
        (arbitraryUpdated t (ordinaryLength n)) events (finalSaved (arbitraryFinalEntry t (ordinaryLength n))) ∧
      events.length ≤ 32 := by
  let u := arbitraryUpdated s (ordinaryLength m)
  let v := arbitraryUpdated t (ordinaryLength n)
  have tailS : u = tailReturned (afterBlocks (updateEntry s)) (tailLength m) :=
    congrArg (tailReturned (afterBlocks (updateEntry s))) (ordinaryTailLength left)
  have tailT : v = tailReturned (afterBlocks (updateEntry t)) (tailLength n) :=
    congrArg (tailReturned (afterBlocks (updateEntry t))) (ordinaryTailLength right)
  have returnS := ordinaryUpdateReturn left
  have returnT := ordinaryUpdateReturn right
  have pcS := (congrArg Cpu.rip tailS).trans returnS.pc
  have pcT := (congrArg Cpu.rip tailT).trans returnT.pc
  have liveS := (congrArg Cpu.ms tailS).trans returnS.live
  have liveT := (congrArg Cpu.ms tailT).trans returnT.live
  have spS := (congrArg (fun r : Cpu => r.regs.get .rsp) tailS).trans returnS.stack
  have spT := (congrArg (fun r : Cpu => r.regs.get .rsp) tailT).trans returnT.stack
  have dispatchS := ordinaryFinalDispatch left
  have dispatchT := ordinaryFinalDispatch right
  obtain ⟨_, argsS, argsT, nArgs⟩ := matchedFragment (wrapperFetch base) dispatchS.args dispatchT.args
    (ordinaryTwoMoves_observed .rdi .rsp .rsi .rbp liveS liveT (pcS.trans pcT.symm))
  have callS := finalArgsView u liveS
  have callT := finalArgsView v liveT
  have sameSP := callS.2.2.2.1.trans
    (spS.trans ((congrArg (fun p : Val => p - 264#64) stack).trans (spT.symm.trans callT.2.2.2.1.symm)))
  obtain ⟨_, jumpS, jumpT, nCall⟩ := matchedCall (wrapperFetch base) dispatchS.call dispatchT.call
    (by decide) (by decide +kernel) sameSP
  have markS := ordinaryFinalMarked left
  have markT := ordinaryFinalMarked right
  have saveSP := dispatchS.stack.trans ((congrArg (fun p : Val => p - 272#64) stack).trans dispatchT.stack.symm)
  have saveObs : blockObservation finalSaveCode (arbitraryFinalEntry s (ordinaryLength m)) =
      blockObservation finalSaveCode (arbitraryFinalEntry t (ordinaryLength n)) := by
    rw [ordinaryScalarObs, ordinaryScalarObs]
    exact callerEnter_tracePublic 8 4 (dispatchS.pc.trans dispatchT.pc.symm) saveSP dispatchS.live dispatchT.live
  obtain ⟨_, saveS, saveT, nSave⟩ := matchedFragment (finalFetch base) markS.save markT.save saveObs
  refine ⟨_, (argsS.append jumpS).append saveS, (argsT.append jumpT).append saveT, ?_⟩
  rw [List.length_append, List.length_append, nArgs, nCall, nSave]
  decide +kernel

private theorem finalSavedPublic {base s m extent a} (call : CallerEntry base s m extent a) :
    let saved := finalSaved (arbitraryFinalEntry s (ordinaryLength m))
    saved.rip = base + 496#64 + 14#64 ∧ saved.ms = none ∧
      saved.regs.get .rdi = s.regs.get .rsp - 264#64 := by
  let f := arbitraryFinalEntry s (ordinaryLength m)
  have dispatch := ordinaryFinalDispatch call
  have entered : run finalSaveCode f = Crypto.Poly1305.X86_64.enteredCaller f 8#64 4 :=
    Crypto.Poly1305.X86_64.caller_enter_execution f 8#64 4 dispatch.live
  have shape := Crypto.Poly1305.X86_64.entered_caller_state f 8#64 4
  change (run finalSaveCode f).rip = _ ∧ (run finalSaveCode f).ms = _ ∧ (run finalSaveCode f).regs.get .rdi = _
  rw [entered]
  refine ⟨?_, shape.1.trans dispatch.live, ?_⟩
  · rw [shape.2.1, show f.rip = _ from dispatch.pc]
    rfl
  · rw [shape.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
    exact dispatch.context

set_option maxRecDepth 16384 in
theorem ordinaryMarkerMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (size : m.bytes.size = n.bytes.size) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS)
        (finalSaved (arbitraryFinalEntry s (ordinaryLength m))) events
        (finalMarked (arbitraryFinalEntry s (ordinaryLength m))) ∧
      LinkedReplay base (logicalAuthority base t n extentT)
        (finalSaved (arbitraryFinalEntry t (ordinaryLength n))) events
        (finalMarked (arbitraryFinalEntry t (ordinaryLength n))) ∧ events.length = 7 := by
  let u := finalSaved (arbitraryFinalEntry s (ordinaryLength m))
  let v := finalSaved (arbitraryFinalEntry t (ordinaryLength n))
  obtain ⟨pcS, liveS, contextS⟩ := finalSavedPublic left
  obtain ⟨pcT, liveT, contextT⟩ := finalSavedPublic right
  have ctx := contextS.trans ((congrArg (fun p : Val => p - 264#64) stack).trans contextT.symm)
  have count : ordinaryLength m = ordinaryLength n := congrArg (BitVec.ofNat 64) size
  have obs : blockObservation finalMarkerCode u = blockObservation finalMarkerCode v := by
    rw [marker_observed u _ liveS (ordinaryFinalCount left),
      marker_observed v _ liveT (ordinaryFinalCount right), pcS, pcT, ctx, count]
  exact matchedFragment (finalFetch base) (ordinaryFinalMarked left).mark (ordinaryFinalMarked right).mark obs

end Crypto.SHA512Blocks.X86_64.Caller
