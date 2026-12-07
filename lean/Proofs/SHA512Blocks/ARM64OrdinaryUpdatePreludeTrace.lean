import Proofs.SHA512Blocks.ARM64OrdinaryResult
import Proofs.SHA512OneShot.ARM64UpdateFrontTraceCore

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code save_code_events)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public_after_transfer)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Block.ARM64 (updateFrontCodeAt updateShortCodeAt)
open Crypto.SHA512OneShot.ARM64 (updateFront_effect_at updateFront_tracePublic_at updateBlockGate_effect_at)

private theorem frontChecked : checkStraightLine update 28 (updateFrontCodeAt 88#64) = true := by decide +kernel
private theorem gateChecked : checkStraightLine update 148 (updateShortCodeAt 28#64) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem updatePrelude_trace_at {base length : Word} {s t : Arm64.State}
    (openA : UpdatePreludeGrants s length) (openB : UpdatePreludeGrants t length)
    (pcA : s.pc = base) (pcB : t.pc = base)
    (codeA : (update base).CodeLoaded s.mem) (codeB : (update base).CodeLoaded t.mem)
    (awakeA : s.status = .Running) (awakeB : t.status = .Running)
    (identical : s.sp = t.sp)
    (context : (updatePushed s).readReg64 .x0 = (updatePushed t).readReg64 .x0)
    (descriptor : (updatePushed s).readReg64 .x1 = (updatePushed t).readReg64 .x1) :
    ∃ events, LinkedReplay s events (updateGate s) ∧ LinkedReplay t events (updateGate t) ∧ events.length ≤ 64 := by
  have enterA : updatePushed s = enteredState s 112#64 :=
    enter_code s _ openA.aligned openA.bottom openA.save
  have enterB : updatePushed t = enteredState t 112#64 :=
    enter_code t _ openB.aligned openB.bottom openB.save
  have pos (u : Arm64.State) (h : u.pc = base) : u.pc = base + BitVec.ofNat 64 0 := by simpa using h
  have liveA := (congrArg Arm64.State.status enterA).trans awakeA
  have liveB := (congrArg Arm64.State.status enterB).trans awakeB
  obtain ⟨es, saveA⟩ := fragment_replay update_frame.1 (pos s pcA) codeA liveA
  obtain ⟨fs, saveB⟩ := fragment_replay update_frame.1 (pos t pcB) codeB liveB
  have saveSteps := saveA.decoded_events.trans ((save_code_events s 112#64 openA.aligned openA.bottom openA.save).trans
    ((congrArg₂ (fun pc sp => Crypto.HMACSHA256.ARM64.frameEnterEvents pc sp 112#64) (pcA.trans pcB.symm) identical).trans
      ((save_code_events t 112#64 openB.aligned openB.bottom openB.save).symm.trans saveB.decoded_events.symm)))
  have saveForms := checkStraightLine_permitted update_frame.1
  have pushA : (updatePushed s).pc = base + 28#64 :=
    (congrArg Arm64.State.pc enterA).trans (congrArg (· + 28#64) pcA)
  have pushB : (updatePushed t).pc = base + 28#64 :=
    (congrArg Arm64.State.pc enterB).trans (congrArg (· + 28#64) pcB)
  have pushedStack := (congrArg Arm64.State.sp enterA).trans
    ((congrArg (· - 112#64) identical).trans (congrArg Arm64.State.sp enterB).symm)
  have frontA := updateFront_effect_at (updatePushed s) length openA.front 88#64
  have frontB := updateFront_effect_at (updatePushed t) length openB.front 88#64
  obtain ⟨gs, first⟩ := fragment_replay frontChecked pushA (saveA.keeps_code saveForms codeA) (frontA.status.trans liveA)
  obtain ⟨hs, second⟩ := fragment_replay frontChecked pushB (saveB.keeps_code saveForms codeB) (frontB.status.trans liveB)
  have frontSteps := first.decoded_events.trans ((updateFront_tracePublic_at 88#64 openA.front openB.front
    (pushA.trans pushB.symm) pushedStack
    context descriptor).trans second.decoded_events.symm)
  have frontForms := checkStraightLine_permitted frontChecked
  have atGate (u : Arm64.State) (g : UpdatePreludeGrants u length) (up : (updatePushed u).pc = base + 28#64) :
      (updateFront u).pc = base + 148#64 := by
    rw [show (updateFront u).pc = _ from (updateFront_effect_at _ length g.front 88#64).pc, up, BitVec.add_assoc]
    rfl
  have gatesA := updateBlockGate_effect_at (updateFront s) 28#64
  have gatesB := updateBlockGate_effect_at (updateFront t) 28#64
  obtain ⟨is, gateA⟩ := fragment_replay gateChecked (atGate s openA pushA)
    (first.keeps_code frontForms (saveA.keeps_code saveForms codeA)) (gatesA.status.trans (frontA.status.trans liveA))
  obtain ⟨js, gateB⟩ := fragment_replay gateChecked (atGate t openB pushB)
    (second.keeps_code frontForms (saveB.keeps_code saveForms codeB)) (gatesB.status.trans (frontB.status.trans liveB))
  have known : PublicRegisters [21#5] (updateFront s) (updateFront t) := by
    refine ⟨(atGate s openA pushA).trans (atGate t openB pushB).symm, frontA.stack.trans (pushedStack.trans frontB.stack.symm), ?_⟩
    intro r member
    have rel := List.mem_singleton.mp member
    subst r
    exact frontA.count.trans frontB.count.symm
  have gateSteps := replay_public_after_transfer (outputs := [2#5]) gateA gateB known
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have gateForms := linkLocal (checkStraightLine_permitted gateChecked)
  refine ⟨_, ((LinkedReplay.from saveA (linkLocal saveForms)).append (LinkedReplay.from first (linkLocal frontForms))).append
    (LinkedReplay.from gateA gateForms),
    ((saveSteps.symm ▸ LinkedReplay.from saveB (linkLocal saveForms)).append
      (frontSteps.symm ▸ LinkedReplay.from second (linkLocal frontForms))).append
      (gateSteps.1.symm ▸ LinkedReplay.from gateB gateForms), ?_⟩
  simp only [List.length_append, saveA.event_count, first.event_count, gateA.event_count]
  decide +kernel

set_option maxRecDepth 8192 in
theorem ordinaryUpdatePrelude_trace {base : Word} (a b : Invocation base) (same : a.PubliclyAgrees b) :
    ∃ events, LinkedReplay (updateEntry a.view) events a.updateGateState ∧
      LinkedReplay (updateEntry b.view) events b.updateGateState ∧ events.length ≤ 64 := by
  have x := ordinaryUpdateStage a
  have y := ordinaryUpdateStage b
  have openA := ordinaryUpdateFront a
  have openB := ordinaryUpdateFront b
  have count : a.lengthWord = b.lengthWord := congrArg (BitVec.ofNat 64) same.length
  have g : UpdatePreludeGrants (updateEntry b.view) a.lengthWord :=
    (congrArg (UpdatePreludeGrants (updateEntry b.view)) count).mpr openB.grants
  exact updatePrelude_trace_at openA.grants g x.pc y.pc x.text y.text x.running y.running
    (x.stack.trans ((congrArg (· - 304#64) same.stack).trans y.stack.symm))
    (openA.context.trans ((congrArg (· - 304#64) same.stack).trans openB.context.symm))
    (openA.descriptor.trans (same.descriptor.trans openB.descriptor.symm))

end Crypto.SHA512Blocks.ARM64.Caller
