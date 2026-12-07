import Proofs.SHA512Blocks.ARM64OrdinaryDigestTrace
import Proofs.SHA512Block.ARM64SeedPadViewsTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.SHA512Block.ARM64 (seedLengthCode seedLengthRun seedLength_tracePublic)
open Crypto.SHA512OneShot.ARM64 (length_effect)

structure OrdinaryLengthCursor (base : Word) (call : Invocation base) : Prop where
  pc : call.lengthSite.pc = base + 464#64 + 128#64
  running : call.lengthSite.status = .Running
  text : (final (base + 464#64)).CodeLoaded call.lengthSite.mem

set_option maxRecDepth 8192 in
theorem ordinaryLengthCursor {base : Word} (call : Invocation base) : OrdinaryLengthCursor base call := by
  by_cases short : call.lengthWord.toNat % 128 < 112
  · have same : call.lengthSite = call.finalSelected := if_pos short
    have guard := ordinaryFinalSelection call
    have pc := guard.pc.trans (congrArg ((base + 464#64) + ·) (if_pos short))
    exact ⟨(congrArg Arm64.State.pc same).trans pc, (congrArg Arm64.State.status same).trans guard.running,
      (congrArg (fun s : Arm64.State => (final (base + 464#64)).CodeLoaded s.mem) same).mpr guard.text⟩
  · have extra := ordinaryFinalExtra call (Nat.le_of_not_gt short)
    have same : call.lengthSite = clearExtraBuffer call.afterExtra := if_neg short
    obtain ⟨clear, pc, live⟩ := clearExtra_replays call.afterExtra extra.returnedPC extra.code extra.live extra.clear
    exact ⟨(congrArg Arm64.State.pc same).trans pc, (congrArg Arm64.State.status same).trans live,
      (congrArg (fun s : Arm64.State => (final (base + 464#64)).CodeLoaded s.mem) same).mpr
        (clear.keepCode extra.code)⟩

private theorem lengthChecked : checkStraightLine final 128 seedLengthCode = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem ordinaryLengthAndCall_trace {base : Word} (a b : Invocation base) (sp : a.view.sp = b.view.sp) :
    ∃ events, LinkedReplay a.lengthSite events a.lastCore ∧ LinkedReplay b.lengthSite events b.lastCore ∧ events.length ≤ 16 := by
  have x := ordinaryLengthSite a
  have y := ordinaryLengthSite b
  have cursorX := ordinaryLengthCursor a
  have cursorY := ordinaryLengthCursor b
  have emitX := length_effect a.lengthSite a.lengthWord x.encode
  have emitY := length_effect b.lengthSite b.lengthWord y.encode
  obtain ⟨trackX, pathX⟩ := fragment_replay lengthChecked cursorX.pc cursorX.text (emitX.status.trans cursorX.running)
  obtain ⟨trackY, pathY⟩ := fragment_replay lengthChecked cursorY.pc cursorY.text (emitY.status.trans cursorY.running)
  have stack := x.stack.trans ((congrArg (· - 400#64) sp).trans y.stack.symm)
  have pub : PublicRegisters [19#5, 21#5] a.lengthSite b.lengthSite := by
    refine ⟨cursorX.pc.trans cursorY.pc.symm, stack, ?_⟩
    intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact x.context.trans ((congrArg (· - 304#64) sp).trans y.context.symm)
    · exact x.buffer.trans ((congrArg (fun s : Word => s - 304#64 + 72#64) sp).trans y.buffer.symm)
  have tracks := seedLength_tracePublic pathX pathY pub
  have forms := checkStraightLine_permitted lengthChecked
  have loadX : (final (base + 464#64)).CodeLoaded a.lastPad.mem := pathX.keeps_code forms cursorX.text
  have loadY : (final (base + 464#64)).CodeLoaded b.lastPad.mem := pathY.keeps_code forms cursorY.text
  have lastX := ordinaryLast a
  have lastY := ordinaryLast b
  obtain ⟨events, cutX, cutY⟩ := shortEntry_public lastX.paddedPC lastY.paddedPC
    (emitX.status.trans cursorX.running) (emitY.status.trans cursorY.running)
    (emitX.stack.trans (stack.trans emitY.stack.symm)) loadX loadY
  have callForms : (shortArgs ++ [shortBranch]).all Crypto.Ed25519.PublicKey.ARM64.linkedInstruction = true := by decide +kernel
  have lx := LinkedReplay.from pathX (linkLocal forms)
  have ly := LinkedReplay.from pathY (linkLocal forms)
  refine ⟨trackX ++ events, lx.append (LinkedReplay.from cutX callForms),
    ((congrArg (fun es => LinkedReplay b.lengthSite es b.lastPad) tracks.symm).mp ly).append (LinkedReplay.from cutY callForms), ?_⟩
  simp only [List.length_append, pathX.event_count, cutX.event_count]
  decide +kernel

end Crypto.SHA512Blocks.ARM64.Caller
