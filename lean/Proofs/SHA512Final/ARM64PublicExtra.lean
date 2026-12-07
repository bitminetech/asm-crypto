import Proofs.SHA512Final.ARM64PublicPrefix
import Proofs.SHA512Final.ARM64LongPadding
import Proofs.SHA512Blocks.ARM64OrdinaryLengthSite
import Proofs.SHA512OneShot.ARM64ClearTraceCore

namespace Crypto.SHA512Final.ARM64

open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.Reference.SHA512Final (Input)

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

theorem blocks_agree {base s t u v} (a : BlocksSite base s u) (b : BlocksSite base t v)
    (rsp : s.sp = t.sp) (ctx : s.readReg64 .x0 = t.readReg64 .x0)
    (ret : u.readReg64 .lr = v.readReg64 .lr) : PubliclyAgrees u v :=
  ⟨⟨a.pc.trans b.pc.symm, a.stack.trans ((congrArg (· - 96#64) rsp).trans b.stack.symm),
    a.data.trans ((congrArg (· + 72#64) ctx).trans b.data.symm),
    a.context.trans (ctx.trans b.context.symm)⟩, a.count.trans b.count.symm, ret⟩

private structure ClearSite (base : Word) (s u : Arm64.State) : Prop where
  pc : u.pc = base + 464#64 + 108#64
  text : (final (base + 464#64)).CodeLoaded u.mem
  live : u.status = .Running
  stack : u.sp = s.sp - 96#64
  buffer : u.readReg64 .x21 = s.readReg64 .x0 + 72#64
  clear : ∀ i : Fin 14, u.mem.canWrite (u.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 8192 in
private theorem clear_site {base s a} (entry : BorrowEntry base s a) (tail : TailLoaded s a)
    (long : 112 ≤ a.count.toNat % 128) : ClearSite base s (afterExtra s a) := by
  let before := selected s a
  let next := extraEntry before
  let back := afterExtra s a
  have prior := padding_replays entry.toOpeningEntry tail
  have pos := prior.pc.trans (congrArg ((base + 464#64) + ·) (if_neg (Nat.not_lt_of_ge long)))
  have effect := extraEntry_effect before pos
  obtain ⟨site, admitted⟩ := extra_borrow entry tail long
  have agree : PubliclyAgrees next next := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨_, _, run, _, forms, _⟩ := admitted.publicTrace admitted agree
  have path : LinkedReplay next _ back := LinkedReplay.from run (linkLocal forms)
  have codeAtCall : (final (base + 464#64)).CodeLoaded next.mem := effect.memory.symm ▸ prior.text
  have text := path.keepsCode codeAtCall
  have buffer : back.readReg64 .x21 = s.readReg64 .x0 + 72#64 :=
    (admitted.result.registers.regs 21 (by decide)).trans
      ((show next.readReg64 .x21 = before.readReg64 .x21 from rfl).trans prior.buffer)
  exact ⟨admitted.result.returns.trans effect.link, text, admitted.result.running.trans site.live,
    admitted.result.stack.trans site.stack, buffer, (before_length_replays entry tail).2 long⟩

set_option maxRecDepth 8192 in
private theorem clear_public {base s t u v} (x : ClearSite base s u) (y : ClearSite base t v)
    (stack : s.sp = t.sp) (ctx : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ events, LinkedReplay u events (clearExtraBuffer u) ∧
      LinkedReplay v events (clearExtraBuffer v) ∧ events.length ≤ 64 := by
  have opening (s : Arm64.State) : (runDecoded clearIndex s).status = s.status ∧
      (runDecoded clearIndex s).sp = s.sp ∧ (runDecoded clearIndex s).pc = s.pc + 4#64 := ⟨rfl, rfl, rfl⟩
  have position (s : Arm64.State) (pc : s.pc = base + 464#64 + 108#64) :
      (runDecoded clearIndex s).pc = base + 464#64 + 112#64 := by
    rw [(opening s).2.2, pc, BitVec.add_assoc]
    rfl
  have sameStack := x.stack.trans ((congrArg (· - 96#64) stack).trans y.stack.symm)
  have sameData := x.buffer.trans ((congrArg (· + 72#64) ctx).trans y.buffer.symm)
  have opens := (opening u).1.trans x.live
  have opent := (opening v).1.trans y.live
  obtain ⟨es, first⟩ := fragment_replay clearIndexChecked x.pc x.text opens
  obtain ⟨_, second⟩ := fragment_replay clearIndexChecked y.pc y.text opent
  have known : PublicRegisters [] u v := ⟨x.pc.trans y.pc.symm, sameStack, by simp⟩
  have same := replay_public first second known (by intro impossible; exact Bool.noConfusion impossible) (by decide +kernel)
  have forms := checkStraightLine_permitted clearIndexChecked
  obtain ⟨events, tailX, tailY, bound⟩ := clearPrefix_trace_at clearWordChecked (position _ x.pc)
    (position _ y.pc) (first.keeps_code forms x.text) (second.keeps_code forms y.text) opens opent
    (indexEffects u).2.1 (indexEffects v).2.1 (clearReady _ x.clear) (clearReady _ y.clear)
    same.2.stack ((indexEffects u).2.2.trans (sameData.trans (indexEffects v).2.2.symm)) 14 (by decide)
  refine ⟨es ++ events, (LinkedReplay.from first (linkLocal forms)).append tailX,
    (same.1.symm ▸ LinkedReplay.from second (linkLocal forms)).append tailY, ?_⟩
  simp only [List.length_append, first.event_count, bound]
  decide +kernel

set_option maxRecDepth 8192 in
theorem extra_public {base s t a b} (left : BorrowEntry base s a) (right : BorrowEntry base t b)
    (tailA : TailLoaded s a) (tailB : TailLoaded t b) (agree : PublicAgreement s t a b) :
    ∃ events, LinkedReplay (selected s a) events (beforeLength s a.count) ∧
      LinkedReplay (selected t b) events (beforeLength t b.count) ∧ events.length ≤ 16100 := by
  have x := padding_replays left.toOpeningEntry tailA
  have y := padding_replays right.toOpeningEntry tailB
  by_cases short : a.count.toNat % 128 < 112
  · have sameA : beforeLength s a.count = selected s a := if_pos short
    have sameB : beforeLength t b.count = selected t b := if_pos (agree.count ▸ short)
    exact ⟨[], (congrArg (LinkedReplay (selected s a) []) sameA).mpr (.nil _ x.live),
      (congrArg (LinkedReplay (selected t b) []) sameB).mpr (.nil _ y.live), by simp⟩
  · have shortB : ¬b.count.toNat % 128 < 112 := agree.count ▸ short
    have longA := Nat.le_of_not_gt short
    have longB := Nat.le_of_not_gt shortB
    have pcA := x.pc.trans (congrArg ((base + 464#64) + ·) (if_neg short))
    have pcB := y.pc.trans (congrArg ((base + 464#64) + ·) (if_neg shortB))
    have stack := x.stack.trans ((congrArg (· - 96#64) agree.stack).trans y.stack.symm)
    obtain ⟨es, firstA, firstB, firstBound⟩ := extraDispatch_trace pcA pcB x.text y.text x.live y.live stack
    obtain ⟨siteA, admittedA⟩ := extra_borrow left tailA longA
    obtain ⟨siteB, admittedB⟩ := extra_borrow right tailB longB
    have ret := (extraEntry_effect (selected s a) pcA).link.trans (extraEntry_effect (selected t b) pcB).link.symm
    obtain ⟨_, fs, coreA, coreB, forms, coreBound⟩ :=
      admittedA.publicTrace admittedB (blocks_agree siteA siteB agree.stack agree.state ret)
    obtain ⟨gs, clearA, clearB, clearBound⟩ :=
      clear_public (clear_site left tailA longA) (clear_site right tailB longB) agree.stack agree.state
    have sameA : beforeLength s a.count = clearExtraBuffer (afterExtra s a) := if_neg short
    have sameB : beforeLength t b.count = clearExtraBuffer (afterExtra t b) := if_neg shortB
    have backA : LinkedReplay (extraEntry (selected s a)) fs (afterExtra s a) := LinkedReplay.from coreA (linkLocal forms)
    have backB : LinkedReplay (extraEntry (selected t b)) fs (afterExtra t b) := LinkedReplay.from coreB (linkLocal forms)
    refine ⟨(es ++ fs) ++ gs,
      (congrArg (LinkedReplay (selected s a) _) sameA).mpr ((firstA.append backA).append clearA),
      (congrArg (LinkedReplay (selected t b) _) sameB).mpr ((firstB.append backB).append clearB), ?_⟩
    simp only [List.length_append]
    change fs.length ≤ 16006 at coreBound
    omega

end Crypto.SHA512Final.ARM64
