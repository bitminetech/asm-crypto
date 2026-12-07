import Proofs.Ed25519PublicKey.ARM64PowerLoopTrace
import Proofs.Ed25519PublicKey.ARM64CallerReturnTrace
import Proofs.Ed25519PublicKey.ARM64PowerFrameTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay
  enter_caller leave_caller run_append)
open Crypto.Reference.SHA512Block (Word)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

structure PowerPublicInvocation (base : Word) (s : Arm64.State) : Prop where
  place : PowerPlacement base s
  frame : SnapshotFrameGrant s
  seed : PowerSeedAccess (powerSaved s)
  tail : PowerReturnMath base s
  returns : (powerReturned base s).pc = s.readReg64 .lr

private theorem powerSavedSP (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (powerSaved s).sp = s.sp - 160#64 := by
  unfold powerSaved powerSave
  rw [enter_caller s _ frame.aligned frame.frameAligned frame.write]
  change s.sp - 96#64 - 64#64 = s.sp - 160#64
  rw [BitVec.sub_sub]
  rfl

private theorem powerSavedSource (s : Arm64.State) :
    (powerSaved s).readReg64 .x0 = s.readReg64 .x0 :=
  (decoded_register_frame (· == 0) powerSave s (by decide +kernel)).regs 0 (by decide)

private theorem powerSavedTable (s : Arm64.State) :
    (powerSaved s).readReg64 .x1 = s.readReg64 .x1 :=
  (decoded_register_frame (· == 1) powerSave s (by decide +kernel)).regs 1 (by decide)

private theorem powerSetup_table (s : Arm64.State) :
    (runDecoded powerSetup s).readReg64 .x21 = s.readReg64 .x1 := by
  let registers : List Arm64.Instr := [.logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0,
    .logicalShift .W64 .ORR .x21 .xzr .x1 .LSL 0]
  let rest := powerSetup.drop 2
  have split : powerSetup = registers ++ rest := rfl
  have body : (runDecoded rest (runDecoded registers s)).readReg64 .x21 =
      (runDecoded registers s).readReg64 .x21 :=
    (decoded_register_frame (· == 21) rest (runDecoded registers s) (by decide +kernel)).regs 21 (by decide)
  have pts : (runDecoded registers s).readReg64 .x21 = s.readReg64 .x1 := by
    simp (config := {decide := true}) [registers, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.advancePC, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.RegFile.read, Arm64.RegFile.write]
  rw [split, run_append]
  exact body.trans pts

private theorem powerEntered_table (s : Arm64.State) :
    (powerEntered s).readReg64 .x21 = s.readReg64 .x1 :=
  (powerSetup_table (powerSaved s)).trans (powerSavedTable s)

private theorem powerFragment_observed {base : Word} {s : Arm64.State}
    {off : Nat} {code : List Arm64.Instr} (forms : checkStraightLine powerProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (powerProgram base).CodeLoaded s.mem)
    (running : (runDecoded code s).status = .Running) :
    LinkedReplay s (decodedEvents code s) (runDecoded code s) ∧
      (powerProgram base).CodeLoaded (runDecoded code s).mem := by
  obtain ⟨_, ran⟩ := fragment_replay forms pc loaded running
  have valid := checkStraightLine_permitted forms
  have allowed : code.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i h
    simp [linkedInstruction, List.all_eq_true.mp valid i h]
  exact ⟨ran.decoded_events ▸ LinkedReplay.from ran allowed, ran.keeps_code valid loaded⟩

private theorem powerStart_observed {base s} (p : PowerPlacement base s) :
    LinkedReplay s (decodedEvents powerSave s ++ decodedEvents powerSetup (powerSaved s)) (powerEntered s) := by
  have saved := powerFragment_observed power_decodes.1 (by simpa using p.pc) p.text p.saveLive
  have setup := powerFragment_observed power_decodes.2.1 p.savePC saved.2 p.enterLive
  exact saved.1.append setup.1

private theorem powerStart_public {base s t} (a : PowerPublicInvocation base s) (b : PowerPublicInvocation base t)
    (sp : s.sp = t.sp) (src : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ e, LinkedReplay s e (powerEntered s) ∧ LinkedReplay t e (powerEntered t) ∧ e.length ≤ 128 := by
  have first := callerEnter_tracePublic 64 (a.place.pc.trans b.place.pc.symm) sp
    a.frame.aligned b.frame.aligned a.frame.frameAligned b.frame.frameAligned a.frame.write b.frame.write
  have savedSP := (powerSavedSP s a.frame).trans ((congrArg (· - 160#64) sp).trans (powerSavedSP t b.frame).symm)
  have source := (powerSavedSource s).trans (src.trans (powerSavedSource t).symm)
  have setup := powerSetup_tracePublic a.seed b.seed (a.place.savePC.trans b.place.savePC.symm) savedSP source
  have same : decodedEvents powerSave s ++ decodedEvents powerSetup (powerSaved s) =
      decodedEvents powerSave t ++ decodedEvents powerSetup (powerSaved t) := congrArg₂ List.append first setup
  exact ⟨_, powerStart_observed a.place, same.symm ▸ powerStart_observed b.place,
    by simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel⟩

private theorem powerLeaving_pc (s : Arm64.State) (aligned : ((s.sp + 64#64) &&& 15#64 == 0#64) = true)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded powerRestore s).pc = s.mem.read64 (s.sp + 64#64 + 8#64) :=
  congrArg Arm64.State.pc (leave_caller s 64#12 aligned read)

private theorem powerLeaving_copiedPC (s : Arm64.State)
    (aligned : ((s.sp + 64#64) &&& 15#64 == 0#64) = true)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded powerRestore (powerStatusReady s)).pc =
      s.mem.read64 (s.sp + 64#64 + 8#64) := by
  have frame := powerStatus_frame s
  have a : (((powerStatusReady s).sp + 64#64) &&& 15#64 == 0#64) = true := by
    rw [frame.1]; exact aligned
  have r : ∀ i : Fin 12, (powerStatusReady s).mem.canRead
      ((powerStatusReady s).sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frame.1, frame.2.1]; exact read
  exact (powerLeaving_pc _ a r).trans (by rw [frame.1, frame.2.1])

private theorem powerExit_link {base s} (a : PowerPublicInvocation base s) :
    (powerCopied base s).mem.read64 ((powerCopied base s).sp + 64#64 + 8#64) = s.readReg64 .lr :=
  (powerLeaving_copiedPC (powerCopied base s) a.tail.aligned a.tail.readable).symm.trans a.returns

private def powerEndEvents (base : Word) (s : Arm64.State) :=
  decodedEvents powerOutput (powerFinished base s) ++ decodedEvents [powerStatus] (powerCopied base s) ++
    decodedEvents powerRestore (powerStatusReady (powerCopied base s))

private theorem powerStatus_pc {base s} (p : PowerPlacement base s) :
    (powerStatusReady (powerCopied base s)).pc = base + 148#64 := by
  rw [(powerStatus_frame _).2.2.2, p.copyPC, BitVec.add_assoc]
  rfl

private theorem powerFinish_observed {base s} (p : PowerPlacement base s) :
    LinkedReplay (powerFinished base s) (powerEndEvents base s) (powerReturned base s) := by
  have out := powerFragment_observed power_decodes.2.2.2.2.2.2.2.2.1 p.finishPC p.finishText p.copyLive
  have status := powerFragment_observed powerStatus_decodes p.copyPC out.2
    ((powerStatus_frame _).2.2.1.trans p.copyLive)
  have tail := powerFragment_observed power_decodes.2.2.2.2.2.2.2.2.2 (powerStatus_pc p) status.2 p.retLive
  exact (out.1.append status.1).append tail.1

private theorem powerStatus_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents [powerStatus] s = decodedEvents [powerStatus] t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] : List Crypto.ARM64.Imported.InstructionObservation) =
      [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem powerRestore_public (s t : Arm64.State)
    (pc : (powerStatusReady s).pc = (powerStatusReady t).pc) (sp : s.sp = t.sp)
    (as_ : ((s.sp + 64#64) &&& 15#64 == 0#64) = true)
    (at_ : ((t.sp + 64#64) &&& 15#64 == 0#64) = true)
    (rs : ∀ i : Fin 12, s.mem.canRead (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (rt : ∀ i : Fin 12, t.mem.canRead (t.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (lr : s.mem.read64 (s.sp + 64#64 + 8#64) = t.mem.read64 (t.sp + 64#64 + 8#64)) :
    decodedEvents powerRestore (powerStatusReady s) =
      decodedEvents powerRestore (powerStatusReady t) := by
  have a := powerStatus_frame s
  have b := powerStatus_frame t
  apply callerLeave_tracePublic 64 pc (a.1.trans (sp.trans b.1.symm))
  · rw [a.1]; exact as_
  · rw [b.1]; exact at_
  · rw [a.1, a.2.1]; exact rs
  · rw [b.1, b.2.1]; exact rt
  · rw [a.1, a.2.1, b.1, b.2.1]; exact lr

private theorem powerFinish_public {base s t} (a : PowerPublicInvocation base s) (b : PowerPublicInvocation base t)
    (sp : (powerFinished base s).sp = (powerFinished base t).sp)
    (dst : s.readReg64 .x2 = t.readReg64 .x2) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ e, LinkedReplay (powerFinished base s) e (powerReturned base s) ∧
      LinkedReplay (powerFinished base t) e (powerReturned base t) ∧ e.length ≤ 128 := by
  have copy := powerCopy_tracePublic a.tail.copy b.tail.copy (a.place.finishPC.trans b.place.finishPC.symm)
    sp (a.tail.destination.trans (dst.trans b.tail.destination.symm))
  have lastStack := (powerOutput_stack (powerFinished base s)).trans (sp.trans (powerOutput_stack (powerFinished base t)).symm)
  have lastLR := (powerExit_link a).trans (lr.trans (powerExit_link b).symm)
  have moved := powerStatus_public (a.place.copyPC.trans b.place.copyPC.symm) lastStack
  have tail := powerRestore_public (powerCopied base s) (powerCopied base t)
    ((powerStatus_pc a.place).trans (powerStatus_pc b.place).symm) lastStack
    a.tail.aligned b.tail.aligned a.tail.readable b.tail.readable lastLR
  have same : powerEndEvents base s = powerEndEvents base t := congrArg₂ List.append (congrArg₂ List.append copy moved) tail
  exact ⟨_, powerFinish_observed a.place, same.symm ▸ powerFinish_observed b.place,
    by simp only [powerEndEvents, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem power_linkedTracePublic_count {base s t} (a : PowerPublicInvocation base s) (b : PowerPublicInvocation base t)
    (sp : s.sp = t.sp) (dst : s.readReg64 .x2 = t.readReg64 .x2) (src : s.readReg64 .x0 = t.readReg64 .x0)
    (table : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ e, LinkedReplay s e (powerReturned base s) ∧ LinkedReplay t e (powerReturned base t) ∧ e.length ≤ 255 * 8256 + 256 := by
  obtain ⟨start, startA, startB, startCount⟩ := powerStart_public a b sp src
  have enterSP := (powerEntered_stack s a.frame).trans ((congrArg (fun top => top - 96#64 - 64#64) sp).trans
    (powerEntered_stack t b.frame).symm)
  have enterTable := (powerEntered_table s).trans (table.trans (powerEntered_table t).symm)
  obtain ⟨body, midA, midB, bodyCount⟩ := powerLoop_linkedTracePublic_count a.place b.place enterSP enterTable 255 (by decide)
  have finalSP := (powerPrefix_stack a.place 255 (by decide)).trans
    (enterSP.trans (powerPrefix_stack b.place 255 (by decide)).symm)
  obtain ⟨last, outA, outB, lastCount⟩ := powerFinish_public a b finalSP dst lr
  exact ⟨start ++ body ++ last, (startA.append midA).append outA, (startB.append midB).append outB, by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem power_linkedTracePublic {base s t} (a : PowerPublicInvocation base s) (b : PowerPublicInvocation base t)
    (sp : s.sp = t.sp) (dst : s.readReg64 .x2 = t.readReg64 .x2) (src : s.readReg64 .x0 = t.readReg64 .x0)
    (table : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ e, LinkedReplay s e (powerReturned base s) ∧ LinkedReplay t e (powerReturned base t) := by
  obtain ⟨e, a', b', _⟩ := power_linkedTracePublic_count a b sp dst src table lr
  exact ⟨e, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
