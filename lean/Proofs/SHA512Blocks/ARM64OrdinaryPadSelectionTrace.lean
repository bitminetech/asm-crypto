import Proofs.SHA512Blocks.ARM64OrdinaryExtraTrace
import Proofs.SHA512Block.ARM64SeedFrameTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public replay_public_after_transfer)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Block.ARM64 (SeedRoutine seedFrame_enter seedFrame_savePublic finalSaved finalSaved_pc
  finalArgs finalArgs_effect seedSkipCode)
open Crypto.SHA512OneShot.ARM64 (padBlock padBlock_result padBranch_effect)

private theorem finalSaveChecked : checkStraightLine final 0 SeedRoutine.finalize.save = true := by decide +kernel
private theorem finalArgsChecked : checkStraightLine final 28 finalArgs = true := by decide +kernel
private theorem selectChecked : checkStraightLine final 80 seedSkipCode = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem ordinaryFinalSave_trace {base : Word} (a b : Invocation base) (sp : a.view.sp = b.view.sp) :
    ∃ events, LinkedReplay a.finalEntryState events a.finalStart ∧ LinkedReplay b.finalEntryState events b.finalStart ∧ events.length ≤ 32 := by
  let s := a.finalEntryState
  let t := b.finalEntryState
  let u := finalSaved s
  let v := finalSaved t
  let x := ordinaryFinalSite a
  let y := ordinaryFinalSite b
  have savedX := seedFrame_enter .finalize s x.frame
  have savedY := seedFrame_enter .finalize t y.frame
  have pcX : s.pc = base + 464#64 + BitVec.ofNat 64 0 := by rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero]; exact x.pc
  have pcY : t.pc = base + 464#64 + BitVec.ofNat 64 0 := by rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero]; exact y.pc
  obtain ⟨events, first⟩ := fragment_replay finalSaveChecked pcX x.text (savedX.status.trans x.running)
  obtain ⟨other, second⟩ := fragment_replay finalSaveChecked pcY y.text (savedY.status.trans y.running)
  have stack := x.stack.trans ((congrArg (· - 304#64) sp).trans y.stack.symm)
  have equal := first.decoded_events.trans
    ((seedFrame_savePublic .finalize x.frame y.frame (x.pc.trans y.pc.symm) stack).trans second.decoded_events.symm)
  have forms := checkStraightLine_permitted finalSaveChecked
  have readyX := finalArgs_effect u
  have readyY := finalArgs_effect v
  have savedPC (w : Invocation base) : (finalSaved w.finalEntryState).pc = base + 464#64 + 28#64 :=
    (finalSaved_pc _ (ordinaryFinalSite w).frame).trans (congrArg (· + 28#64) (ordinaryFinalSite w).pc)
  obtain ⟨es, tailX⟩ := fragment_replay finalArgsChecked (savedPC a) (first.keeps_code forms x.text)
    (readyX.status.trans (savedX.status.trans x.running))
  obtain ⟨fs, tailY⟩ := fragment_replay finalArgsChecked (savedPC b) (second.keeps_code forms y.text)
    (readyY.status.trans (savedY.status.trans y.running))
  have location : u.sp = v.sp := savedX.stack.trans
    ((congrArg (fun q : Word => q - 96#64 - SeedRoutine.finalize.locals) stack).trans savedY.stack.symm)
  have agreed : PublicRegisters [] u v := ⟨(savedPC a).trans (savedPC b).symm, location, by simp⟩
  have tailMatch := replay_public tailX tailY agreed (by intro unable; exact Bool.noConfusion unable) (by decide +kernel)
  have tailForms := checkStraightLine_permitted finalArgsChecked
  refine ⟨events ++ es, (LinkedReplay.from first (linkLocal forms)).append (LinkedReplay.from tailX (linkLocal tailForms)),
    (equal.symm ▸ LinkedReplay.from second (linkLocal forms)).append
      (tailMatch.1.symm ▸ LinkedReplay.from tailY (linkLocal tailForms)), ?_⟩
  simp only [List.length_append, first.event_count, tailX.event_count]
  decide +kernel

set_option maxRecDepth 8192 in
theorem ordinaryThroughSelection_trace {base : Word} (a b : Invocation base)
    (length : a.message.bytes.size = b.message.bytes.size) (sp : a.view.sp = b.view.sp) :
    ∃ events, LinkedReplay a.finalEntryState events a.finalSelected ∧ LinkedReplay b.finalEntryState events b.finalSelected ∧ events.length ≤ 750 := by
  let s := padBlock a.finalStart (a.lengthWord.toNat % 128)
  let t := padBlock b.finalStart (b.lengthWord.toNat % 128)
  have x := ordinaryPaddingSite a
  have y := ordinaryPaddingSite b
  have builtA := padBlock_result a.finalStart a.lengthWord x.grants
  have builtB := padBlock_result b.finalStart b.lengthWord y.grants
  have pos (c : Invocation base) : (padBlock c.finalStart (c.lengthWord.toNat % 128)).pc = base + 464#64 + 80#64 := by
    have placement := ordinaryPaddingSite c
    rw [(padBlock_result c.finalStart c.lengthWord placement.grants).pc, placement.pc, BitVec.add_assoc, BitVec.add_assoc base]
    rfl
  obtain ⟨begin, saveA, saveB, beginBound⟩ := ordinaryFinalSave_trace a b sp
  obtain ⟨padding, fillA, fillB, fillBound⟩ := ordinaryPad_trace a b length sp
  have liveA := (padBranch_effect s a.lengthWord builtA.storedCount).status.trans (builtA.status.trans x.running)
  have liveB := (padBranch_effect t b.lengthWord builtB.storedCount).status.trans (builtB.status.trans y.running)
  obtain ⟨es, tailA⟩ := fragment_replay selectChecked (pos a) (fillA.keepsCode x.text) liveA
  obtain ⟨fs, tailB⟩ := fragment_replay selectChecked (pos b) (fillB.keepsCode y.text) liveB
  have sameCount := builtA.storedCount.trans ((congrArg (BitVec.ofNat 64) length).trans builtB.storedCount.symm)
  have sameSP := builtA.stack.trans (x.stack.trans ((congrArg (· - 400#64) sp).trans (y.stack.symm.trans builtB.stack.symm)))
  have agreed : PublicRegisters [9#5] s t := ⟨(pos a).trans (pos b).symm, sameSP, by
    intro r seen
    have eq := List.mem_singleton.mp seen
    subst r
    exact sameCount⟩
  have same := replay_public_after_transfer (outputs := [10#5]) tailA tailB agreed
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have forms := linkLocal (checkStraightLine_permitted selectChecked)
  refine ⟨(begin ++ padding) ++ es, (saveA.append fillA).append (LinkedReplay.from tailA forms),
    (saveB.append fillB).append (same.1.symm ▸ LinkedReplay.from tailB forms), ?_⟩
  simp only [List.length_append, tailA.event_count]
  have : seedSkipCode.length ≤ 4 := by decide +kernel
  omega

end Crypto.SHA512Blocks.ARM64.Caller
