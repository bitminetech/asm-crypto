import Proofs.SHA512Final.ARM64PublicExtra
import Proofs.SHA512Final.ARM64Frame
import Proofs.SHA512Blocks.ARM64OrdinaryRestoreTrace
import Proofs.SHA512Block.ARM64SeedPadViewsTrace

namespace Crypto.SHA512Final.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512Blocks.ARM64 (Subcall)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot.ARM64 (length_effect)

private theorem lengthChecked : checkStraightLine final 128 seedLengthCode = true := by decide +kernel
private theorem resetChecked : checkStraightLine final 168 digestReset = true := by decide +kernel
private theorem statusChecked : checkStraightLine final 196 seedStatusZero = true := by decide +kernel
private theorem restoreChecked : checkStraightLine final 200 SeedRoutine.finalize.restore = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem padded_pc {base s a} (entry : BorrowEntry base s a) (tail : TailLoaded s a) :
    (paddedFinal s a.count).pc = base + 464#64 + 152#64 :=
  (finalPreparation_replays s (preparation_grants entry tail) entry.pc entry.text entry.live).2.1

set_option maxRecDepth 8192 in
theorem last_call_public {base s t a b} (left : BorrowEntry base s a) (right : BorrowEntry base t b)
    (tailA : TailLoaded s a) (tailB : TailLoaded t b) (agree : PublicAgreement s t a b) :
    ∃ events, LinkedReplay (beforeLength s a.count) events (lastEntry s a) ∧
      LinkedReplay (beforeLength t b.count) events (lastEntry t b) ∧ events.length ≤ 16 := by
  let u := beforeLength s a.count
  let v := beforeLength t b.count
  have x := length_state left tailA
  have y := length_state right tailB
  have cu := (before_length_replays left tailA).1
  have cv := (before_length_replays right tailB).1
  have ex := length_effect u a.count (length_grants left tailA)
  have ey := length_effect v b.count (length_grants right tailB)
  obtain ⟨track, runA⟩ := fragment_replay lengthChecked cu.pc cu.text (ex.status.trans cu.live)
  obtain ⟨_, runB⟩ := fragment_replay lengthChecked cv.pc cv.text (ey.status.trans cv.live)
  have stack := x.stack.trans ((congrArg (· - 96#64) agree.stack).trans y.stack.symm)
  have pub : PublicRegisters [19#5, 21#5] u v := by
    refine ⟨cu.pc.trans cv.pc.symm, stack, ?_⟩
    intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact x.context.trans (agree.state.trans y.context.symm)
    · exact x.buffer.trans ((congrArg (· + 72#64) agree.state).trans y.buffer.symm)
  have tracks := seedLength_tracePublic runA runB pub
  have forms := checkStraightLine_permitted lengthChecked
  have loadA : (final (base + 464#64)).CodeLoaded (paddedFinal s a.count).mem := runA.keeps_code forms cu.text
  have loadB : (final (base + 464#64)).CodeLoaded (paddedFinal t b.count).mem := runB.keeps_code forms cv.text
  obtain ⟨events, jumpA, jumpB⟩ := shortEntry_public (padded_pc left tailA) (padded_pc right tailB)
    (ex.status.trans cu.live) (ey.status.trans cv.live) (ex.stack.trans (stack.trans ey.stack.symm)) loadA loadB
  have job : (shortArgs ++ [shortBranch]).all linkedInstruction = true := by decide +kernel
  have frontA : LinkedReplay u track (paddedFinal s a.count) := LinkedReplay.from runA (linkLocal forms)
  have frontB := (congrArg (fun es => LinkedReplay v es (paddedFinal t b.count)) tracks.symm).mp
    (LinkedReplay.from runB (linkLocal forms))
  refine ⟨track ++ events, frontA.append (LinkedReplay.from jumpA job),
    frontB.append (LinkedReplay.from jumpB job), ?_⟩
  simp only [List.length_append, runA.event_count, jumpA.event_count]
  decide +kernel

private structure Back (base : Word) (initial out : Arm64.State) : Prop where
  pc : out.pc = base + 464#64 + 168#64
  stack : out.sp = initial.sp - 96#64
  live : out.status = .Running
  image : (final (base + 464#64)).CodeLoaded out.mem

set_option maxRecDepth 8192 in
private theorem last_block_public {base s t a b} (left : BorrowEntry base s a) (right : BorrowEntry base t b)
    (tailA : TailLoaded s a) (tailB : TailLoaded t b) (agree : PublicAgreement s t a b) :
    ∃ events, LinkedReplay (lastEntry s a) events (shortReturned (paddedFinal s a.count)) ∧
      LinkedReplay (lastEntry t b) events (shortReturned (paddedFinal t b.count)) ∧
      Back base s (shortReturned (paddedFinal s a.count)) ∧ Back base t (shortReturned (paddedFinal t b.count)) ∧
      events.length ≤ 16006 := by
  let u := paddedFinal s a.count
  let v := paddedFinal t b.count
  obtain ⟨siteA, bodyA⟩ := last_block left tailA
  obtain ⟨siteB, bodyB⟩ := last_block right tailB
  have locA := shortEntry_effect u (padded_pc left tailA)
  have locB := shortEntry_effect v (padded_pc right tailB)
  have same := blocks_agree siteA siteB agree.stack agree.state (locA.link.trans locB.link.symm)
  obtain ⟨_, es, aRun, bRun, forms, bound⟩ := bodyA.publicTrace bodyB same
  have pathA : LinkedReplay (lastEntry s a) es (shortReturned u) := LinkedReplay.from aRun (linkLocal forms)
  have pathB : LinkedReplay (lastEntry t b) es (shortReturned v) := LinkedReplay.from bRun (linkLocal forms)
  have resultA := bodyA.result
  have resultB := bodyB.result
  obtain ⟨_, prepA⟩ := siteA.path
  obtain ⟨_, prepB⟩ := siteB.path
  exact ⟨es, pathA, pathB,
    ⟨resultA.returns.trans locA.link, resultA.stack.trans siteA.stack, resultA.running.trans siteA.live,
      pathA.keepsCode (prepA.keepsCode left.text)⟩,
    ⟨resultB.returns.trans locB.link, resultB.stack.trans siteB.stack, resultB.running.trans siteB.live,
      pathB.keepsCode (prepB.keepsCode right.text)⟩, bound⟩

set_option maxRecDepth 8192 in
private theorem digest_reset_public {base s t u v} (a : Back base s u) (b : Back base t v)
    (sp : s.sp = t.sp) :
    ∃ events, LinkedReplay u events (runDecoded digestReset u) ∧
      LinkedReplay v events (runDecoded digestReset v) ∧ events.length ≤ 4 := by
  have unmoved (s : Arm64.State) : (runDecoded digestReset s).status = s.status := rfl
  obtain ⟨events, first⟩ := fragment_replay resetChecked a.pc a.image ((unmoved u).trans a.live)
  obtain ⟨_, second⟩ := fragment_replay resetChecked b.pc b.image ((unmoved v).trans b.live)
  have same : PublicRegisters [] u v :=
    ⟨a.pc.trans b.pc.symm, a.stack.trans ((congrArg (· - 96#64) sp).trans b.stack.symm), by simp⟩
  have matched := replay_public first second same (by intro empty; exact Bool.noConfusion empty) (by decide +kernel)
  have forms := linkLocal (checkStraightLine_permitted resetChecked)
  refine ⟨events, LinkedReplay.from first forms, matched.1.symm ▸ LinkedReplay.from second forms, ?_⟩
  rw [first.event_count]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem tail_public {base s t a b} (left : OutputEntry base s a) (right : OutputEntry base t b)
    (tailA : TailLoaded s a) (tailB : TailLoaded t b) (agree : PublicAgreement s t a b) :
    ∃ events, LinkedReplay (lastEntry s a) events (finalDone s a.count) ∧
      LinkedReplay (lastEntry t b) events (finalDone t b.count) ∧ events.length ≤ 16150 := by
  let u := digestSite s a
  let v := digestSite t b
  obtain ⟨body, compA, compB, backA, backB, bodyBound⟩ :=
    last_block_public left.toBorrowEntry right.toBorrowEntry tailA tailB agree
  obtain ⟨pre, p, q, resetBound⟩ := digest_reset_public backA backB agree.stack
  have x := digest_site left tailA
  have y := digest_site right tailB
  have sameSP := x.stack.trans ((congrArg (· - 96#64) agree.stack).trans y.stack.symm)
  have sameCtx := x.state.trans (agree.state.trans y.state.symm)
  have sameDest := x.output.trans (agree.output.trans y.output.symm)
  obtain ⟨digits, nativeA, nativeB⟩ :=
    digest_public x.grant y.grant x.pc y.pc x.text y.text x.live y.live sameSP sameCtx sameDest
  have forms : (digestLoopCode 8).all linkedInstruction = true := by decide +kernel
  have wroteA : LinkedReplay u digits (finalOutput s a.count) := LinkedReplay.from nativeA forms
  have wroteB : LinkedReplay v digits (finalOutput t b.count) := LinkedReplay.from nativeB forms
  have next {s out} (site : DigestSite base s out) : (emitDigest out 8).pc = base + 464#64 + 196#64 := by
    have emit := emitDigest_effect out site.grant 8 (by decide)
    rw [emit.pc, if_pos rfl, site.pc, BitVec.add_assoc]
    rfl
  have live {s out} (site : DigestSite base s out) : (emitDigest out 8).status = .Running :=
    (emitDigest_effect out site.grant 8 (by decide)).status.trans site.live
  obtain ⟨ending, restoreA, restoreB, endBound⟩ := restore_trace_at .finalize statusChecked restoreChecked
    (final_return_grants left tailA) (final_return_grants right tailB) (next x) (next y)
    (wroteA.keepsCode x.text) (wroteB.keepsCode y.text) (live x) (live y) agree.stack agree.returnPC
  refine ⟨((body ++ pre) ++ digits) ++ ending, ((compA.append p).append wroteA).append restoreA,
    ((compB.append q).append wroteB).append restoreB, ?_⟩
  simp only [List.length_append, nativeA.event_count]
  have digestBound : (digestLoopCode 8).length ≤ 100 := by decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem public_trace {base s t a b} (left : OutputEntry base s a) (right : OutputEntry base t b)
    (tailA : TailLoaded s a) (tailB : TailLoaded t b) (agree : PublicAgreement s t a b) :
    ∃ events, LinkedReplay s events (finalDone s a.count) ∧ LinkedReplay t events (finalDone t b.count) ∧
      events.length ≤ 33100 := by
  obtain ⟨pre, a0, b0, n0⟩ := prefix_public left.toOpeningEntry right.toOpeningEntry agree
  obtain ⟨extra, a1, b1, n1⟩ := extra_public left.toBorrowEntry right.toBorrowEntry tailA tailB agree
  obtain ⟨last, a2, b2, n2⟩ := last_call_public left.toBorrowEntry right.toBorrowEntry tailA tailB agree
  obtain ⟨finish, a3, b3, n3⟩ := tail_public left right tailA tailB agree
  refine ⟨((pre ++ extra) ++ last) ++ finish, ((a0.append a1).append a2).append a3,
    ((b0.append b1).append b2).append b3, ?_⟩
  simp only [List.length_append]
  omega

end Crypto.SHA512Final.ARM64
