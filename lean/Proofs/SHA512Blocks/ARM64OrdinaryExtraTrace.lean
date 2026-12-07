import Proofs.SHA512Blocks.ARM64OrdinaryLengthTrace
import Proofs.SHA512OneShot.ARM64ClearTraceCore

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded instructionObservation InstructionObservation)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public call_observation_public)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)
open Crypto.SHA512Blocks.ARM64 (PubliclyAgrees returned)
open Crypto.SHA512OneShot.ARM64 (clearIndex clearPrefix_trace_at clearWord)

private theorem extraArgsChecked : checkStraightLine final 92 extraArgs = true := by decide +kernel
private theorem clearIndexChecked : checkStraightLine final 108 clearIndex = true := by decide +kernel
private theorem clearWordChecked : checkStraightLine final 112 clearWord = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem extraDispatch_trace {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 92#64) (pcT : t.pc = base + 92#64)
    (codeS : (final base).CodeLoaded s.mem) (codeT : (final base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ events, LinkedReplay s events (extraEntry s) ∧ LinkedReplay t events (extraEntry t) ∧ events.length ≤ 8 := by
  have argsLive (u : Arm64.State) : (extraCall u).status = u.status := rfl
  have argsPC (u : Arm64.State) : (extraCall u).pc = u.pc + 12#64 := by
    change u.pc + 4#64 + 4#64 + 4#64 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have atJmp (u : Arm64.State) (pc : u.pc = base + 92#64) : (extraCall u).pc = base + 104#64 := by
    rw [argsPC, pc, BitVec.add_assoc]
    rfl
  obtain ⟨events, first⟩ := fragment_replay extraArgsChecked pcS codeS ((argsLive s).trans liveS)
  obtain ⟨other, second⟩ := fragment_replay extraArgsChecked pcT codeT ((argsLive t).trans liveT)
  have same : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, by simp⟩
  have track := replay_public first second same (by intro impossible; exact Bool.noConfusion impossible) (by decide +kernel)
  have forms := checkStraightLine_permitted extraArgsChecked
  have jumpS := checked_branch (off := 104) (by decide) (atJmp s pcS) final_calls.1
    (first.keeps_code forms codeS) ((argsLive s).trans liveS)
  have jumpT := checked_branch (off := 104) (by decide) (atJmp t pcT) final_calls.1
    (second.keeps_code forms codeT) ((argsLive t).trans liveT)
  have sameJump : instructionObservation extraBranch (extraCall s) = instructionObservation extraBranch (extraCall t) :=
    call_observation_public _ track.2.pc track.2.stack
  have obs := congrArg (fun x => [x]) sameJump
  have callForms : ([extraBranch] : List Arm64.Instr).all linkedInstruction = true := by decide +kernel
  have tailS : LinkedReplay (extraCall s) [instructionObservation extraBranch (extraCall s)] (extraEntry s) :=
    LinkedReplay.from jumpS callForms
  have tailT : LinkedReplay (extraCall t) [instructionObservation extraBranch (extraCall t)] (extraEntry t) :=
    LinkedReplay.from jumpT callForms
  have tailT' := (congrArg (fun es => LinkedReplay (extraCall t) es (extraEntry t)) obs.symm).mp tailT
  refine ⟨_, (LinkedReplay.from first (linkLocal forms)).append tailS,
    (track.1.symm ▸ LinkedReplay.from second (linkLocal forms)).append tailT', ?_⟩
  simp only [List.length_append, first.event_count, List.length_singleton]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem ordinaryExtraCompression_trace {base : Word} (a b : Invocation base)
    (longA : 112 ≤ a.lengthWord.toNat % 128) (longB : 112 ≤ b.lengthWord.toNat % 128) (sp : a.view.sp = b.view.sp) :
    ∃ events, LinkedReplay a.extraEntryState events a.afterExtra ∧ LinkedReplay b.extraEntryState events b.afterExtra ∧ events.length ≤ 16006 := by
  let x := ordinaryFinalExtra a longA
  let y := ordinaryFinalExtra b longB
  have link (c : Invocation base) (long : 112 ≤ c.lengthWord.toNat % 128) :
      c.extraEntryState.readReg64 .lr = base + 464#64 + 108#64 := by
    have pc := (ordinaryFinalSelection c).pc.trans (congrArg ((base + 464#64) + ·) (if_neg (Nat.not_lt.mpr long)))
    exact (extraEntry_effect c.finalSelected pc).link
  have same : PubliclyAgrees a.extraEntryState b.extraEntryState := ⟨
    ⟨x.inputs.pc.trans y.inputs.pc.symm,
     x.inputs.stack.trans ((congrArg (· - 400#64) sp).trans y.inputs.stack.symm),
     x.inputs.data.trans ((congrArg (fun q : Word => q - 304#64 + 72#64) sp).trans y.inputs.data.symm),
     x.inputs.context.trans ((congrArg (· - 304#64) sp).trans y.inputs.context.symm)⟩,
     x.inputs.count.trans y.inputs.count.symm, (link a longA).trans (link b longB).symm⟩
  obtain ⟨ops, events, p, q, forms, count⟩ := x.compression.publicTrace y.compression same
  have back (c : Invocation base) : returned c.extraEntryState (1#64 : Word).toNat = c.afterExtra := by
    unfold Invocation.afterExtra extraReturned Invocation.extraEntryState Invocation.finalSelected
    rfl
  exact ⟨events, (congrArg (LinkedReplay a.extraEntryState events) (back a)).mp (LinkedReplay.from p (linkLocal forms)),
    (congrArg (LinkedReplay b.extraEntryState events) (back b)).mp (LinkedReplay.from q (linkLocal forms)), count⟩

set_option maxRecDepth 8192 in
private theorem ordinaryClear_trace {base : Word} (a b : Invocation base)
    (longA : 112 ≤ a.lengthWord.toNat % 128) (longB : 112 ≤ b.lengthWord.toNat % 128) (sp : a.view.sp = b.view.sp) :
    ∃ events, LinkedReplay a.afterExtra events (clearExtraBuffer a.afterExtra) ∧
      LinkedReplay b.afterExtra events (clearExtraBuffer b.afterExtra) ∧ events.length ≤ 64 := by
  let x := ordinaryFinalExtra a longA
  let y := ordinaryFinalExtra b longB
  let u := runDecoded clearIndex a.afterExtra
  let v := runDecoded clearIndex b.afterExtra
  have opening (s : Arm64.State) : (runDecoded clearIndex s).status = s.status ∧
      (runDecoded clearIndex s).sp = s.sp ∧ (runDecoded clearIndex s).pc = s.pc + 4#64 := ⟨rfl, rfl, rfl⟩
  have position (s : Arm64.State) (pc : s.pc = base + 464#64 + 108#64) :
      (runDecoded clearIndex s).pc = base + 464#64 + 112#64 := by
    rw [(opening s).2.2, pc, BitVec.add_assoc]
    rfl
  have stack (c : Invocation base) (long : 112 ≤ c.lengthWord.toNat % 128) :
      c.afterExtra.sp = c.view.sp - 400#64 :=
    (ordinaryFinalExtra c long).compression.result.stack.trans (ordinaryFinalExtra c long).inputs.stack
  have buffer (c : Invocation base) (long : 112 ≤ c.lengthWord.toNat % 128) :
      c.afterExtra.readReg64 .x21 = c.view.sp - 304#64 + 72#64 :=
    ((ordinaryFinalExtra c long).compression.result.registers.regs 21 (by decide)).trans
      ((show c.extraEntryState.readReg64 .x21 = c.finalSelected.readReg64 .x21 from rfl).trans (ordinaryFinalSelection c).buffer)
  have sameStack := (stack a longA).trans ((congrArg (· - 400#64) sp).trans (stack b longB).symm)
  have sameData := (buffer a longA).trans ((congrArg (fun q : Word => q - 304#64 + 72#64) sp).trans (buffer b longB).symm)
  have opens : u.status = .Running := (opening a.afterExtra).1.trans x.live
  have opent : v.status = .Running := (opening b.afterExtra).1.trans y.live
  obtain ⟨es, first⟩ := fragment_replay clearIndexChecked x.returnedPC x.code opens
  obtain ⟨fs, second⟩ := fragment_replay clearIndexChecked y.returnedPC y.code opent
  have known : PublicRegisters [] a.afterExtra b.afterExtra := ⟨x.returnedPC.trans y.returnedPC.symm, sameStack, by simp⟩
  have same := replay_public first second known (by intro impossible; exact Bool.noConfusion impossible) (by decide +kernel)
  have forms := checkStraightLine_permitted clearIndexChecked
  obtain ⟨events, tailX, tailY, bound⟩ := clearPrefix_trace_at clearWordChecked (position _ x.returnedPC)
    (position _ y.returnedPC) (first.keeps_code forms x.code) (second.keeps_code forms y.code) opens opent
    (indexEffects a.afterExtra).2.1 (indexEffects b.afterExtra).2.1 (clearReady _ x.clear) (clearReady _ y.clear)
    same.2.stack ((indexEffects a.afterExtra).2.2.trans (sameData.trans (indexEffects b.afterExtra).2.2.symm)) 14 (by decide)
  refine ⟨es ++ events, (LinkedReplay.from first (linkLocal forms)).append tailX,
    (same.1.symm ▸ LinkedReplay.from second (linkLocal forms)).append tailY, ?_⟩
  simp only [List.length_append, first.event_count, bound]
  decide +kernel

set_option maxRecDepth 8192 in
theorem ordinaryAfterSelection_trace {base : Word} (a b : Invocation base)
    (length : a.message.bytes.size = b.message.bytes.size) (sp : a.view.sp = b.view.sp) :
    ∃ events, LinkedReplay a.finalSelected events a.lengthSite ∧ LinkedReplay b.finalSelected events b.lengthSite ∧ events.length ≤ 16100 := by
  have word : a.lengthWord = b.lengthWord := congrArg (BitVec.ofNat 64) length
  have x := ordinaryFinalSelection a
  have y := ordinaryFinalSelection b
  by_cases short : a.lengthWord.toNat % 128 < 112
  · have sameA : a.lengthSite = a.finalSelected := if_pos short
    have sameB : b.lengthSite = b.finalSelected := if_pos (word ▸ short)
    exact ⟨[], (congrArg (LinkedReplay a.finalSelected []) sameA).mpr (.nil _ x.running),
      (congrArg (LinkedReplay b.finalSelected []) sameB).mpr (.nil _ y.running), by simp⟩
  · have shortB : ¬b.lengthWord.toNat % 128 < 112 := word ▸ short
    have longA := Nat.le_of_not_gt short
    have longB := Nat.le_of_not_gt shortB
    have pcA := x.pc.trans (congrArg ((base + 464#64) + ·) (if_neg short))
    have pcB := y.pc.trans (congrArg ((base + 464#64) + ·) (if_neg shortB))
    have stack := x.stack.trans ((congrArg (· - 400#64) sp).trans y.stack.symm)
    obtain ⟨es, frontA, frontB, frontBound⟩ := extraDispatch_trace pcA pcB x.text y.text x.running y.running stack
    obtain ⟨fs, coreA, coreB, coreBound⟩ := ordinaryExtraCompression_trace a b longA longB sp
    obtain ⟨gs, clearA, clearB, clearBound⟩ := ordinaryClear_trace a b longA longB sp
    have sameA : a.lengthSite = clearExtraBuffer a.afterExtra := if_neg short
    have sameB : b.lengthSite = clearExtraBuffer b.afterExtra := if_neg shortB
    refine ⟨(es ++ fs) ++ gs,
      (congrArg (LinkedReplay a.finalSelected _) sameA).mpr ((frontA.append coreA).append clearA),
      (congrArg (LinkedReplay b.finalSelected _) sameB).mpr ((frontB.append coreB).append clearB), ?_⟩
    simp only [List.length_append]
    omega

end Crypto.SHA512Blocks.ARM64.Caller
