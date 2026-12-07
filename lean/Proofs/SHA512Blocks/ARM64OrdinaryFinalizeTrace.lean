import Proofs.SHA512Blocks.ARM64OrdinaryPadSelectionTrace
import Proofs.SHA512Blocks.ARM64OrdinaryRestoreTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Block.ARM64 (SeedRoutine emitDigest_effect seedStatusZero finalReturning seedFrame_leave)

private theorem resetChecked : checkStraightLine final 168 digestReset = true := by decide +kernel
private theorem statusChecked : checkStraightLine final 196 seedStatusZero = true := by decide +kernel
private theorem restoreChecked : checkStraightLine final 200 SeedRoutine.finalize.restore = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem ordinaryDigestReset_trace {base : Word} (a b : Invocation base) (sp : a.view.sp = b.view.sp)
    {events} (nativeA : LinkedReplay a.lastCore events (shortReturned a.lastPad))
    (nativeB : LinkedReplay b.lastCore events (shortReturned b.lastPad)) :
    ∃ trace, LinkedReplay (shortReturned a.lastPad) trace a.digestLoop ∧
      LinkedReplay (shortReturned b.lastPad) trace b.digestLoop ∧ trace.length ≤ 4 := by
  let x := ordinaryLast a
  let y := ordinaryLast b
  let s := shortReturned a.lastPad
  let t := shortReturned b.lastPad
  have code (c : Invocation base) : (final (base + 464#64)).CodeLoaded c.lastCore.mem := by
    obtain ⟨_, run⟩ := (ordinaryLast c).path
    exact run.keepsCode (c.codeSlice (final (base + 464#64)) 464 rfl
      (by change 464 + (final 0#64).code.length ≤ 2352; decide +kernel) c.caller.image.final)
  have loc (c : Invocation base) : (shortReturned c.lastPad).pc = base + 464#64 + 168#64 := by
    have last := ordinaryLast c
    exact last.compression.result.returns.trans (shortEntry_effect c.lastPad last.paddedPC).link
  have stack (c : Invocation base) : (shortReturned c.lastPad).sp = c.view.sp - 400#64 :=
    (ordinaryLast c).compression.result.stack.trans (ordinaryLast c).inputs.stack
  have awake (v : Arm64.State) : (runDecoded digestReset v).status = v.status := rfl
  have liveA : a.digestLoop.status = .Running := (awake s).trans (x.compression.result.running.trans x.live)
  have liveB : b.digestLoop.status = .Running := (awake t).trans (y.compression.result.running.trans y.live)
  obtain ⟨es, first⟩ := fragment_replay resetChecked (loc a) (nativeA.keepsCode (code a)) liveA
  obtain ⟨fs, second⟩ := fragment_replay resetChecked (loc b) (nativeB.keepsCode (code b)) liveB
  have same : PublicRegisters [] s t :=
    ⟨(loc a).trans (loc b).symm, (stack a).trans ((congrArg (· - 400#64) sp).trans (stack b).symm), by simp⟩
  have matched := replay_public first second same (by intro empty; exact Bool.noConfusion empty) (by decide +kernel)
  have forms := linkLocal (checkStraightLine_permitted resetChecked)
  refine ⟨es, LinkedReplay.from first forms, matched.1.symm ▸ LinkedReplay.from second forms, ?_⟩
  rw [first.event_count]
  decide +kernel

set_option maxRecDepth 8192 in
theorem ordinaryFinalize_trace {base : Word} (a b : Invocation base)
    (length : a.message.bytes.size = b.message.bytes.size) (sp : a.view.sp = b.view.sp)
    (output : a.view.readReg64 .x1 = b.view.readReg64 .x1) :
    ∃ events, LinkedReplay a.finalEntryState events (arbitraryFinalized a.view a.lengthWord) ∧
      LinkedReplay b.finalEntryState events (arbitraryFinalized b.view b.lengthWord) ∧ events.length ≤ 33100 := by
  obtain ⟨es, preA, preB, preBound⟩ := ordinaryThroughSelection_trace a b length sp
  obtain ⟨fs, chooseA, chooseB, chooseBound⟩ := ordinaryAfterSelection_trace a b length sp
  obtain ⟨gs, lengthA, lengthB, lengthBound⟩ := ordinaryLengthAndCall_trace a b sp
  obtain ⟨hs, lastA, lastB, lastBound⟩ := ordinaryLastCompression_trace a b sp
  obtain ⟨is, resetA, resetB, resetBound⟩ := ordinaryDigestReset_trace a b sp lastA lastB
  obtain ⟨js, digestA, digestB, digestBound⟩ := ordinaryDigest_trace a b sp output
  have cursor (c : Invocation base) : (finalOutput c.finalEntryState c.lengthWord).pc = base + 464#64 + 196#64 := by
    have loop := ordinaryDigestLoop c
    have emit := emitDigest_effect c.digestLoop loop.grants 8 (by decide)
    rw [show (finalOutput c.finalEntryState c.lengthWord).pc = _ from emit.pc, if_pos rfl, loop.pc, BitVec.add_assoc]
    rfl
  have live (c : Invocation base) : (finalOutput c.finalEntryState c.lengthWord).status = .Running := by
    have loop := ordinaryDigestLoop c
    exact (emitDigest_effect c.digestLoop loop.grants 8 (by decide)).status.trans loop.live
  have siteA := ordinaryFinalSite a
  have siteB := ordinaryFinalSite b
  have sameStack := siteA.stack.trans ((congrArg (· - 304#64) sp).trans siteB.stack.symm)
  have sameLink := siteA.link.trans siteB.link.symm
  obtain ⟨ks, tailA, tailB, tailBound⟩ := restore_trace_at .finalize statusChecked restoreChecked
    (ordinaryFinalReturnFrame a) (ordinaryFinalReturnFrame b) (cursor a) (cursor b)
    (digestA.keepsCode (ordinaryDigestLoop a).text) (digestB.keepsCode (ordinaryDigestLoop b).text)
    (live a) (live b) sameStack sameLink
  refine ⟨_, ((((((preA.append chooseA).append lengthA).append lastA).append resetA).append digestA).append tailA),
    ((((((preB.append chooseB).append lengthB).append lastB).append resetB).append digestB).append tailB), ?_⟩
  simp only [List.length_append]
  omega

end Crypto.SHA512Blocks.ARM64.Caller
