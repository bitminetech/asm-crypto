import Proofs.Ed25519PublicKey.ARM64MulLoopPublicTrace
import Proofs.Ed25519PublicKey.ARM64MulEntryGeometry
import Proofs.Ed25519PublicKey.ARM64MulNeutralTrace
import Proofs.Ed25519PublicKey.ARM64MulOutputTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents restoreState)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay enter_caller
  releaseLocals leave_caller)
open Crypto.Reference.SHA512Block (Word)

structure MulPublicInvocation (base : Word) (s : Arm64.State) : Prop where
  place : PointMulPlacement base s
  frame : SnapshotFrameGrant s
  table : SnapshotSequenceGrant (mulPointers s) .x2 256
  neutral : MulNeutralGrant s
  rounds : ∀ i < 256, MulRoundResources (mulPrefix s i)
  tail : MulReturnMath s
  returns : (mulReturned s).pc = s.readReg64 .lr

def mulEntryEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents mulSave s ++ decodedEvents mulPointerCode (mulSaved s) ++ decodedEvents mulBaseCode (mulPointers s) ++
    decodedEvents neutralCode (mulBaseSaved s) ++ decodedEvents mulIndexCode (mulNeutral s)

private theorem ptrEvents_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents mulPointerCode s = decodedEvents mulPointerCode t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩, ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩,
      ⟨t.pc + 4#64 + 4#64, t.pc + 4#64 + 4#64 + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem indexEvents_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents mulIndexCode s = decodedEvents mulIndexCode t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem mulSaved_stack (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (mulSaved s).sp = s.sp - 480#64 := by
  unfold mulSaved mulSave
  rw [enter_caller s _ frame.aligned frame.frameAligned frame.write]
  change s.sp - 96#64 - 384#64 = s.sp - 480#64
  rw [BitVec.sub_sub]
  rfl

private theorem ptrKeepsStack (s : Arm64.State) : (runDecoded mulPointerCode s).sp = s.sp := rfl

private theorem mulPointers_stack (s : Arm64.State) :
    (mulPointers s).sp = (mulSaved s).sp := ptrKeepsStack (mulSaved s)

private theorem neutralStack (s : Arm64.State) (ready : MulNeutralGrant s) :
    (mulNeutral s).sp = (mulBaseSaved s).sp :=
  (congrArg Arm64.State.sp (neutralPrefix_run (mulBaseSaved s) 4)).symm.trans
    (neutralPrefix_effect (mulBaseSaved s) ready 4 (by decide)).2.2.1

private theorem mulCopyReady_stack (s : Arm64.State) : (mulCopyReady s).sp = s.sp := rfl

attribute [local irreducible] runDecoded decodedEvents

set_option maxRecDepth 8192 in
theorem mulEntry_tracePublic {base s t} (a : MulPublicInvocation base s) (b : MulPublicInvocation base t)
    (sp : s.sp = t.sp) (table : s.readReg64 .x2 = t.readReg64 .x2) : mulEntryEvents s = mulEntryEvents t := by
  let l := a.place.entry
  let r := b.place.entry
  have shared := congrArg (· - 480#64) sp
  have saveSP := (mulSaved_stack s a.frame).trans (shared.trans (mulSaved_stack t b.frame).symm)
  have prefixEvents := callerEnter_tracePublic 384 (l.pc.trans r.pc.symm) sp a.frame.aligned b.frame.aligned
    a.frame.frameAligned b.frame.frameAligned a.frame.write b.frame.write
  have ptr := ptrEvents_public (l.savedPC.trans r.savedPC.symm) saveSP
  have localS := mulPointers_geometry s a.frame
  have localT := mulPointers_geometry t b.frame
  have snapshot : decodedEvents mulBaseCode (mulPointers s) = decodedEvents mulBaseCode (mulPointers t) :=
    snapshotSequence_tracePublic .x2 256 (.inr rfl) a.table b.table (l.pointersPC.trans r.pointersPC.symm)
      ((mulPointers_stack s).trans (saveSP.trans (mulPointers_stack t).symm))
      (localS.2.1.trans (table.trans localT.2.1.symm)) (localS.1.trans (shared.trans localT.1.symm)) 4 (by decide)
  have baseS := mulBaseSaved_geometry s a.frame a.table
  have baseT := mulBaseSaved_geometry t b.frame b.table
  have baseSP := baseS.1.trans (shared.trans baseT.1.symm)
  have cells := neutralCode_tracePublic a.neutral b.neutral (l.basePC.trans r.basePC.symm) baseSP
    (baseS.2.1.trans (baseSP.trans baseT.2.1.symm))
  have count := indexEvents_public (l.neutralPC.trans r.neutralPC.symm)
    ((neutralStack s a.neutral).trans (baseSP.trans (neutralStack t b.neutral).symm))
  unfold mulEntryEvents
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append prefixEvents ptr)
    snapshot) cells.1) count

private theorem mulFragment_observed {base : Word} {s : Arm64.State}
    {off : Nat} {code : List Arm64.Instr} (forms : checkStraightLine pointMulProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (pointMulProgram base).CodeLoaded s.mem)
    (running : (runDecoded code s).status = .Running) :
    LinkedReplay s (decodedEvents code s) (runDecoded code s) ∧
      (pointMulProgram base).CodeLoaded (runDecoded code s).mem := by
  obtain ⟨_, ran⟩ := fragment_replay forms pc loaded running
  have valid := checkStraightLine_permitted forms
  have allowed : code.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i h
    simp [linkedInstruction, List.all_eq_true.mp valid i h]
  exact ⟨ran.decoded_events ▸ LinkedReplay.from ran allowed, ran.keeps_code valid loaded⟩

private theorem mulEntry_linkedObserved {base s} (p : MulEntryPlacement base s) :
    LinkedReplay s (mulEntryEvents s) (mulEntered s) := by
  have d := pointMul_decodes
  have save := mulFragment_observed d.1 (by simpa using p.pc) p.text p.savedLive
  have ptr := mulFragment_observed d.2.1 p.savedPC save.2 p.pointersLive
  have load := mulFragment_observed d.2.2.1 p.pointersPC ptr.2 p.baseLive
  have init := mulFragment_observed d.2.2.2.1 p.basePC load.2 p.neutralLive
  have index := mulFragment_observed d.2.2.2.2.1 p.neutralPC init.2 p.enteredLive
  exact ((((save.1.append ptr.1).append load.1).append init.1).append index.1)

private theorem mulCopyPrefix_stack (start : Arm64.State) (out : MulOutputCopyAccess start) :
    ∀ n ≤ 4, (mulCopyPrefix start n).sp = start.sp := by
  intro n bound
  induction n with
  | zero => exact mulCopyReady_stack start
  | succ n ih =>
    let j : Fin 4 := ⟨n, by omega⟩
    exact (mulOutputCoordinate_effect _ j (out.coordinate j)).stack.trans (ih (by omega))

private theorem mulOutput_copyShape (s : Arm64.State) : mulOutput s = mulCopyPrefix (mulFinished s) 4 :=
  mulOutput_shape (mulFinished s)

private theorem mulOutput_stack (s : Arm64.State) (tail : MulReturnMath s) :
    (mulOutput s).sp = (mulFinished s).sp :=
  (congrArg Arm64.State.sp (mulOutput_copyShape s)).trans
    (mulCopyPrefix_stack (mulFinished s) tail.output 4 (by decide))

private theorem mulLeaving_pc (s : Arm64.State) (aligned : ((s.sp + 384#64) &&& 15#64 == 0#64) = true)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp + 384#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded mulRestore s).pc = s.mem.read64 (s.sp + 384#64 + 8#64) :=
  congrArg Arm64.State.pc (leave_caller s 384#12 aligned read)

private theorem mulExit_pc (s : Arm64.State) (tail : MulReturnMath s) :
    (mulReturned s).pc = (mulOutput s).mem.read64 ((mulOutput s).sp + 384#64 + 8#64) :=
  mulLeaving_pc (mulOutput s) tail.aligned tail.readable

private theorem mulExit_link {base s} (a : MulPublicInvocation base s) :
    (mulOutput s).mem.read64 ((mulOutput s).sp + 384#64 + 8#64) = s.readReg64 .lr :=
  (mulExit_pc s a.tail).symm.trans a.returns

private theorem mulFinish_linkedObserved {base s} (place : PointMulPlacement base s) :
    LinkedReplay (mulFinished s)
      (decodedEvents mulOutputCode (mulFinished s) ++ decodedEvents mulRestore (mulOutput s))
      (mulReturned s) := by
  have check := pointMul_decodes
  have first := mulFragment_observed check.2.2.2.2.2.2.2.2.2.2.2.2.1 place.outputPC place.outputText place.outputLive
  have last := mulFragment_observed check.2.2.2.2.2.2.2.2.2.2.2.2.2 place.retPC first.2 place.returned
  exact first.1.append last.1

set_option maxRecDepth 8192 in
theorem mulFinish_tracePublic_count {base s t} (a : MulPublicInvocation base s) (b : MulPublicInvocation base t)
    (stack : (mulFinished s).sp = (mulFinished t).sp)
    (dst : s.readReg64 .x0 = t.readReg64 .x0) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events, LinkedReplay (mulFinished s) events (mulReturned s) ∧
      LinkedReplay (mulFinished t) events (mulReturned t) ∧ events.length ≤ 128 := by
  have dsts := a.tail.destination.trans (dst.trans b.tail.destination.symm)
  have copy := mulOutputCode_tracePublic a.tail.output b.tail.output (a.place.outputPC.trans b.place.outputPC.symm) stack dsts
  have returnStack := (mulOutput_stack s a.tail).trans (stack.trans (mulOutput_stack t b.tail).symm)
  have returnPC := (mulExit_link a).trans (lr.trans (mulExit_link b).symm)
  have tail := callerLeave_tracePublic 384 (a.place.retPC.trans b.place.retPC.symm) returnStack
    a.tail.aligned b.tail.aligned a.tail.readable b.tail.readable returnPC
  have same : decodedEvents mulOutputCode (mulFinished s) ++ decodedEvents mulRestore (mulOutput s) =
      decodedEvents mulOutputCode (mulFinished t) ++ decodedEvents mulRestore (mulOutput t) :=
    congrArg₂ List.append copy tail
  exact ⟨_, mulFinish_linkedObserved a.place, same.symm ▸ mulFinish_linkedObserved b.place,
    by simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem pointMul_linkedTracePublic_count {base s t} (a : MulPublicInvocation base s) (b : MulPublicInvocation base t)
    (sp : s.sp = t.sp) (dst : s.readReg64 .x0 = t.readReg64 .x0) (scalar : s.readReg64 .x1 = t.readReg64 .x1)
    (table : s.readReg64 .x2 = t.readReg64 .x2) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events, LinkedReplay s events (mulReturned s) ∧ LinkedReplay t events (mulReturned t) ∧ events.length ≤ 256 * 262960 + 256 := by
  have initS := mulEntry_linkedObserved a.place.entry
  have initT := mulEntry_linkedObserved b.place.entry
  have init := mulEntry_tracePublic a b sp table
  have beginS := mulEntered_geometry s a.frame a.table a.neutral
  have beginT := mulEntered_geometry t b.frame b.table b.neutral
  have sameEntry := beginS.1.trans ((congrArg (· - 480#64) sp).trans beginT.1.symm)
  have scalarPtr := beginS.2.2.trans (scalar.trans beginT.2.2.symm)
  obtain ⟨loopStack, body, middleS, middleT, middleCount⟩ :=
    mulLoop_linkedTracePublic_count a.place b.place a.rounds b.rounds sameEntry scalarPtr 256 (by decide)
  obtain ⟨suffix, doneS, doneT, suffixCount⟩ := mulFinish_tracePublic_count a b loopStack dst lr
  refine ⟨_, (initS.append middleS).append doneS, ((init.symm ▸ initT).append middleT).append doneT, ?_⟩
  have initCount : (mulEntryEvents s).length ≤ 128 := by
    simp only [mulEntryEvents, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    decide +kernel
  simp only [List.length_append]
  omega

set_option maxRecDepth 8192 in
theorem mulFinish_tracePublic {base s t} (a : MulPublicInvocation base s) (b : MulPublicInvocation base t)
    (stack : (mulFinished s).sp = (mulFinished t).sp)
    (dst : s.readReg64 .x0 = t.readReg64 .x0) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events, LinkedReplay (mulFinished s) events (mulReturned s) ∧
      LinkedReplay (mulFinished t) events (mulReturned t) := by
  obtain ⟨events, ps, pt, _⟩ := mulFinish_tracePublic_count a b stack dst lr
  exact ⟨events, ps, pt⟩

set_option maxRecDepth 8192 in
theorem pointMul_linkedTracePublic {base s t} (a : MulPublicInvocation base s) (b : MulPublicInvocation base t)
    (sp : s.sp = t.sp) (dst : s.readReg64 .x0 = t.readReg64 .x0) (scalar : s.readReg64 .x1 = t.readReg64 .x1)
    (table : s.readReg64 .x2 = t.readReg64 .x2) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events, LinkedReplay s events (mulReturned s) ∧ LinkedReplay t events (mulReturned t) := by
  obtain ⟨events, ps, pt, _⟩ := pointMul_linkedTracePublic_count a b sp dst scalar table lr
  exact ⟨events, ps, pt⟩

end Crypto.Ed25519.PublicKey.ARM64
