import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrame
import Proofs.SHA512Block.ARM64SeedWrapper
import Proofs.SHA512Block.ARM64SeedFrameTrace
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment needsFlags)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private theorem localLinked {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

private theorem wrapperBranch_events (call : WrapperCall) {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation call.branch s = instructionObservation call.branch t := by
  cases call <;> change
    (⟨s.pc, s.pc + _, s.sp, s.sp, []⟩ : InstructionObservation) =
    ⟨t.pc, t.pc + _, t.sp, t.sp, []⟩ <;> rw [pc, sp]

set_option maxRecDepth 8192 in
theorem wrapperCall_linkedTracePublic_count (call : WrapperCall) {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + BitVec.ofNat 64 call.offset)
    (pcT : t.pc = base + BitVec.ofNat 64 call.offset)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (wrapperCallee call s) ∧ LinkedReplay t es (wrapperCallee call t) ∧ es.length = 1 := by
  have a := (wrapperCall_replays call base s pcS textS liveS).1
  have b := (wrapperCall_replays call base t pcT textT liveT).1
  have forms : [call.branch].all linkedInstruction = true := by cases call <;> decide +kernel
  have same := wrapperBranch_events call (pcS.trans pcT.symm) sp
  exact ⟨_, LinkedReplay.from a forms, (congrArg (fun e => [e]) same).symm ▸ LinkedReplay.from b forms, rfl⟩

set_option maxRecDepth 8192 in
theorem wrapperArgs_linkedTracePublic_count {base : Word} {s t : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine seedWrapperProgram off code = true)
    (pub : checkPublicFragment [] code = true) (flags : needsFlags code = false)
    (pcS : s.pc = base + BitVec.ofNat 64 off) (pcT : t.pc = base + BitVec.ofNat 64 off)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (liveS : (runDecoded code s).status = .Running) (liveT : (runDecoded code t).status = .Running)
    (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded code s) ∧ LinkedReplay t es (runDecoded code t) ∧
      (runDecoded code s).sp = (runDecoded code t).sp ∧ (runDecoded code s).pc = (runDecoded code t).pc ∧ es.length = code.length := by
  obtain ⟨es, a⟩ := fragment_replay checked pcS textS liveS
  obtain ⟨_, b⟩ := fragment_replay checked pcT textT liveT
  have same : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, by simp⟩
  have observed := replay_public a b same (by rw [flags]; intro no; contradiction) pub
  have forms := localLinked (checkStraightLine_permitted checked)
  exact ⟨es, LinkedReplay.from a forms, observed.1.symm ▸ LinkedReplay.from b forms,
    observed.2.stack, observed.2.pc,
    by rw [a.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]⟩

set_option maxRecDepth 8192 in
theorem wrapperSave_linkedTracePublic_count {base : Word} {s t : Arm64.State}
    (a : SeedFrameGrants s) (b : SeedFrameGrants t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (wrapperSaved s) ∧ LinkedReplay t es (wrapperSaved t) ∧ es.length = SeedRoutine.wrapper.save.length := by
  have checked := (seedFrames_decodes .wrapper).1
  obtain ⟨es, first⟩ := fragment_replay checked
    (show s.pc = base + BitVec.ofNat 64 0 from by simpa using pcS) textS
    ((seedFrame_enter .wrapper s a).status.trans liveS)
  obtain ⟨_, second⟩ := fragment_replay checked
    (show t.pc = base + BitVec.ofNat 64 0 from by simpa using pcT) textT
    ((seedFrame_enter .wrapper t b).status.trans liveT)
  have same := first.decoded_events.trans ((seedFrame_savePublic .wrapper a b (pcS.trans pcT.symm) sp).trans
    second.decoded_events.symm)
  have forms := localLinked (checkStraightLine_permitted checked)
  exact ⟨es, LinkedReplay.from first forms, same.symm ▸ LinkedReplay.from second forms,
    by rw [first.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]⟩

set_option maxRecDepth 8192 in
theorem wrapperCall_linkedTracePublic (call : WrapperCall) {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + BitVec.ofNat 64 call.offset)
    (pcT : t.pc = base + BitVec.ofNat 64 call.offset)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (wrapperCallee call s) ∧ LinkedReplay t es (wrapperCallee call t) := by
  obtain ⟨es, a', b', _⟩ := wrapperCall_linkedTracePublic_count call pcS pcT textS textT liveS liveT sp
  exact ⟨es, a', b'⟩

set_option maxRecDepth 8192 in
theorem wrapperArgs_linkedTracePublic {base : Word} {s t : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine seedWrapperProgram off code = true)
    (pub : checkPublicFragment [] code = true) (flags : needsFlags code = false)
    (pcS : s.pc = base + BitVec.ofNat 64 off) (pcT : t.pc = base + BitVec.ofNat 64 off)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (liveS : (runDecoded code s).status = .Running) (liveT : (runDecoded code t).status = .Running)
    (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded code s) ∧ LinkedReplay t es (runDecoded code t) ∧
      (runDecoded code s).sp = (runDecoded code t).sp ∧ (runDecoded code s).pc = (runDecoded code t).pc := by
  obtain ⟨es, a', b', st, pc, _⟩ := wrapperArgs_linkedTracePublic_count checked pub flags pcS pcT textS textT liveS liveT sp
  exact ⟨es, a', b', st, pc⟩

set_option maxRecDepth 8192 in
theorem wrapperSave_linkedTracePublic {base : Word} {s t : Arm64.State}
    (a : SeedFrameGrants s) (b : SeedFrameGrants t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (seedWrapperProgram base).CodeLoaded s.mem) (textT : (seedWrapperProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (wrapperSaved s) ∧ LinkedReplay t es (wrapperSaved t) := by
  obtain ⟨es, a', b', _⟩ := wrapperSave_linkedTracePublic_count a b pcS pcT textS textT liveS liveT sp
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
