import Proofs.SHA512Final.ARM64Entry
import Proofs.SHA512Block.ARM64SeedFrameTrace

namespace Crypto.SHA512Final.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public replay_public_after_transfer)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot.ARM64 (PadInput padBlock padBlock_result padBranch_effect padTraceCode padTraceCode_local)

private theorem saveChecked : checkStraightLine final 0 SeedRoutine.finalize.save = true := by decide +kernel
private theorem argsChecked : checkStraightLine final 28 finalArgs = true := by decide +kernel
private theorem selectChecked : checkStraightLine final 80 seedSkipCode = true := by decide +kernel

structure PublicAgreement (s t : Arm64.State) (a b : Input) : Prop where
  count : a.count = b.count
  stack : s.sp = t.sp
  state : s.readReg64 .x0 = t.readReg64 .x0
  output : s.readReg64 .x1 = t.readReg64 .x1
  returnPC : s.readReg64 .lr = t.readReg64 .lr

set_option maxRecDepth 8192 in
private theorem opening_public {base s t a b} (left : OpeningEntry base s a) (right : OpeningEntry base t b)
    (sp : s.sp = t.sp) :
    ∃ events, LinkedReplay s events (finalStarted s) ∧ LinkedReplay t events (finalStarted t) ∧
      events.length ≤ 32 := by
  let u := finalSaved s
  let v := finalSaved t
  have sx := seedFrame_enter .finalize s (frameGrants left)
  have sy := seedFrame_enter .finalize t (frameGrants right)
  have pcS : s.pc = base + BitVec.ofNat 64 0 := by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using left.pc
  have pcT : t.pc = base + BitVec.ofNat 64 0 := by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using right.pc
  obtain ⟨events, first⟩ := fragment_replay saveChecked pcS left.text (sx.status.trans left.live)
  obtain ⟨_, second⟩ := fragment_replay saveChecked pcT right.text (sy.status.trans right.live)
  have equal := first.decoded_events.trans
    ((seedFrame_savePublic .finalize (frameGrants left) (frameGrants right) (left.pc.trans right.pc.symm) sp).trans
      second.decoded_events.symm)
  have forms := checkStraightLine_permitted saveChecked
  have savePC {z c} (entry : OpeningEntry base z c) : (finalSaved z).pc = base + 28#64 :=
    (finalSaved_pc _ (frameGrants entry)).trans (congrArg (· + 28#64) entry.pc)
  obtain ⟨es, restS⟩ := fragment_replay argsChecked (savePC left) (first.keeps_code forms left.text)
    ((finalArgs_effect u).status.trans (sx.status.trans left.live))
  obtain ⟨_, restT⟩ := fragment_replay argsChecked (savePC right) (second.keeps_code forms right.text)
    ((finalArgs_effect v).status.trans (sy.status.trans right.live))
  have location : u.sp = v.sp := sx.stack.trans
    ((congrArg (fun q : Word => q - 96#64 - SeedRoutine.finalize.locals) sp).trans sy.stack.symm)
  have agreed : PublicRegisters [] u v := ⟨(savePC left).trans (savePC right).symm, location, by simp⟩
  have rest := replay_public restS restT agreed (by intro impossible; exact Bool.noConfusion impossible) (by decide +kernel)
  have finalForms := linkLocal (checkStraightLine_permitted argsChecked)
  refine ⟨events ++ es, (LinkedReplay.from first (linkLocal forms)).append (LinkedReplay.from restS finalForms),
    (equal.symm ▸ LinkedReplay.from second (linkLocal forms)).append
      (rest.1.symm ▸ LinkedReplay.from restT finalForms), ?_⟩
  simp only [List.length_append, first.event_count, restS.event_count]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem prefix_public {base s t a b} (left : OpeningEntry base s a) (right : OpeningEntry base t b)
    (agree : PublicAgreement s t a b) :
    ∃ events, LinkedReplay s events (selected s a) ∧ LinkedReplay t events (selected t b) ∧
      events.length ≤ 750 := by
  let u := finalStarted s
  let v := finalStarted t
  let p := padBlock u (a.count.toNat % 128)
  let q := padBlock v (a.count.toNat % 128)
  have x := opening_replays left
  have y := opening_replays right
  have padT : PadInput v a.count := agree.count.symm ▸ y.grants
  have sp : u.sp = v.sp := x.stack.trans ((congrArg (· - 96#64) agree.stack).trans y.stack.symm)
  have state : u.readReg64 .x19 = v.readReg64 .x19 := x.state.trans (agree.state.trans y.state.symm)
  have buffer : u.readReg64 .x21 = v.readReg64 .x21 :=
    x.buffer.trans ((congrArg (· + 72#64) agree.state).trans y.buffer.symm)
  obtain ⟨save, saveS, saveT, saveBound⟩ := opening_public left right agree.stack
  obtain ⟨fill, padS, padTReplay⟩ := finalPad_tracePublic a.count x.grants padT x.pc y.pc x.text y.text
    x.live y.live sp state buffer
  have builtS := padBlock_result u a.count x.grants
  have builtT := padBlock_result v a.count padT
  have posS : p.pc = base + 80#64 := by rw [show p.pc = _ from builtS.pc, x.pc, BitVec.add_assoc]; rfl
  have posT : q.pc = base + 80#64 := by rw [show q.pc = _ from builtT.pc, y.pc, BitVec.add_assoc]; rfl
  have liveS := (padBranch_effect p a.count builtS.storedCount).status.trans (builtS.status.trans x.live)
  have liveT := (padBranch_effect q a.count builtT.storedCount).status.trans (builtT.status.trans y.live)
  have forms := padTraceCode_local (a.count.toNat % 128)
  obtain ⟨es, selectS⟩ := fragment_replay selectChecked posS (padS.keeps_code forms x.text) liveS
  obtain ⟨_, selectT⟩ := fragment_replay selectChecked posT (padTReplay.keeps_code forms y.text) liveT
  have controls : PublicRegisters [9#5] p q :=
    ⟨posS.trans posT.symm, builtS.stack.trans (sp.trans builtT.stack.symm), by
      intro r seen
      have reg := List.mem_singleton.mp seen
      subst r
      exact builtS.storedCount.trans builtT.storedCount.symm⟩
  have equal := replay_public_after_transfer (outputs := [10#5]) selectS selectT controls
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have leftPath := (saveS.append (LinkedReplay.from padS (linkLocal forms))).append
    (LinkedReplay.from selectS (linkLocal (checkStraightLine_permitted selectChecked)))
  have rightPath := (saveT.append (LinkedReplay.from padTReplay (linkLocal forms))).append
    (equal.1.symm ▸ LinkedReplay.from selectT (linkLocal (checkStraightLine_permitted selectChecked)))
  have target : paddingBranch t a.count = selected t b := congrArg (paddingBranch t) agree.count
  refine ⟨(save ++ fill) ++ es, leftPath, target ▸ rightPath, ?_⟩
  simp only [List.length_append, padS.event_count, selectS.event_count]
  have loop (n : Nat) : (paddingLoopCode n).length = n * 5 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have count : (zeroTestCode ++ zeroByteCode).length = 5 := rfl
      rw [paddingLoopCode, List.length_append, ih, count]
      omega
  simp only [padTraceCode, List.length_append, loop]
  have marker : seedMarkerCode.length = 5 := rfl
  have test : zeroTestCode.length = 2 := rfl
  have select : seedSkipCode.length ≤ 4 := by decide +kernel
  omega

end Crypto.SHA512Final.ARM64
