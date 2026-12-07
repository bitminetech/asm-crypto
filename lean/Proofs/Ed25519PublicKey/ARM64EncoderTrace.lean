import Proofs.Ed25519PublicKey.ARM64EncoderPowerBindingCore
import Proofs.Ed25519PublicKey.ARM64EncoderFinishTrace
import Proofs.Ed25519PublicKey.ARM64PowerBoundaryTrace
import Proofs.Ed25519PublicKey.ARM64EncoderPowerInputs

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Poly1305.ARM64 (enter_caller)

structure EncoderPublicInvocation (base : Word) (s : Arm64.State) : Prop where
  place : PointEncodePlacement base s
  save : SnapshotFrameGrant s
  power : PowerPublicInvocation (base + 976#64) (encPowerEntry s)
  restoredPower : EncoderPowerBindings base s
  restore : EncoderRestoreAccess (encodeStored base s)
  returns : (encodeReturned base s).pc = s.readReg64 .lr

private theorem encSavedSP (s : Arm64.State) (f : SnapshotFrameGrant s) :
    (encSaved s).sp = s.sp - 192#64 := by
  unfold encSaved encodeSave
  rw [enter_caller s _ f.aligned f.frameAligned f.write]
  change s.sp - 96#64 - 96#64 = s.sp - 192#64
  rw [BitVec.sub_sub]
  rfl

private def encCallTrace (pc sp : Word) : Nat → List InstructionObservation
  | 0 => [⟨pc, pc + (976#64 - 52#64), sp, sp, []⟩]
  | i + 1 => ⟨pc, pc + 4#64, sp, sp, []⟩ :: encCallTrace (pc + 4#64) sp i

private theorem encPowerCall_observes (s : Arm64.State) :
    decodedEvents encodePowerArgs s ++ [instructionObservation (.bl (976#64 - 52#64)) (runDecoded encodePowerArgs s)] =
      encCallTrace s.pc s.sp 5 := rfl

private def encoderEntryEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents encodeSave s ++ decodedEvents encodePowerArgs (encSaved s) ++
    [instructionObservation (.bl (976#64 - 52#64)) (runDecoded encodePowerArgs (encSaved s))]

private theorem encoderEntry_observed {base s} (p : PointEncodePlacement base s) :
    LinkedReplay s (encoderEntryEvents s) (encPowerEntry s) := by
  have d := encode_decodes
  have save := encoderFragment_observed d.1 (by simpa using p.pc) p.text p.saveLive
  have prep := encoderFragment_observed d.2.1 p.powLink.pc p.powLink.text p.powLink.live
  have branch := (pointEncode_replays base s p).powLink.entry
  have valid : ([Arm64.Instr.bl (976#64 - 52#64)] : List Arm64.Instr).all linkedInstruction = true := by
    decide +kernel
  exact (save.1.append prep.1).append (LinkedReplay.from branch valid)

private theorem encoderEntry_public {base s t} (a : EncoderPublicInvocation base s) (b : EncoderPublicInvocation base t)
    (sp : s.sp = t.sp) :
    ∃ e, LinkedReplay s e (encPowerEntry s) ∧ LinkedReplay t e (encPowerEntry t) ∧ e.length ≤ 128 := by
  have saved : decodedEvents encodeSave s = decodedEvents encodeSave t :=
    callerEnter_tracePublic 96 (a.place.pc.trans b.place.pc.symm) sp
      a.save.aligned b.save.aligned a.save.frameAligned b.save.frameAligned a.save.write b.save.write
  have site := a.place.powLink.pc.trans b.place.powLink.pc.symm
  have h := (encSavedSP s a.save).trans ((congrArg (· - 192#64) sp).trans (encSavedSP t b.save).symm)
  have tail : encCallTrace (encSaved s).pc (encSaved s).sp 5 = encCallTrace (encSaved t).pc (encSaved t).sp 5 := by
    rw [site, h]
  have same : encoderEntryEvents s = encoderEntryEvents t := by
    unfold encoderEntryEvents
    rw [List.append_assoc, List.append_assoc, encPowerCall_observes, encPowerCall_observes, saved, tail]
  exact ⟨_, encoderEntry_observed a.place, same.symm ▸ encoderEntry_observed b.place,
    by simp only [encoderEntryEvents, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length,
      List.length_cons, List.length_nil]; decide +kernel⟩

private theorem encPowerLinks {base s t} (a : PointEncodePlacement base s) (b : PointEncodePlacement base t) :
    (encPowerEntry s).readReg64 .lr = (encPowerEntry t).readReg64 .lr :=
  (linkedBranch_effect (runDecoded encodePowerArgs (encSaved s)) _).link.trans
    ((congrArg (· + 4#64) (a.powLink.site.trans b.powLink.site.symm)).trans
      (linkedBranch_effect (runDecoded encodePowerArgs (encSaved t)) _).link.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem encoder_linkedTracePublic_count {base s t} (a : EncoderPublicInvocation base s) (b : EncoderPublicInvocation base t)
    (sp : s.sp = t.sp) (dst : s.readReg64 .x0 = t.readReg64 .x0)
    (point : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ e, LinkedReplay s e (encodeReturned base s) ∧ LinkedReplay t e (encodeReturned base t) ∧ e.length ≤ 255 * 8256 + 16896 := by
  obtain ⟨_, firstA, firstB, firstCount⟩ := encoderEntry_public a b sp
  have beforeA := encPowerEntry_arguments s a.save
  have beforeB := encPowerEntry_arguments t b.save
  have stack := (encoderPowerEntry_stack s a.save).trans
    ((congrArg (· - 192#64) sp).trans (encoderPowerEntry_stack t b.save).symm)
  have x0 := beforeA.1.trans (stack.trans beforeB.1.symm)
  have x1 := beforeA.2.1.trans ((congrArg (· + 64#64) point).trans beforeB.2.1.symm)
  have x2 := a.restoredPower.exponentPointer.trans b.restoredPower.exponentPointer.symm
  obtain ⟨_, powA, powB, powerCount⟩ := power_linkedTracePublic_count a.power b.power stack x0 x1 x2 (encPowerLinks a.place b.place)
  have same : EncoderPublicPointers (encPowered base s) (encPowered base t) :=
    ⟨a.restoredPower.frame.trans (stack.trans b.restoredPower.frame.symm),
      a.restoredPower.destination.trans (dst.trans b.restoredPower.destination.symm),
      a.restoredPower.pointPointer.trans (point.trans b.restoredPower.pointPointer.symm)⟩
  obtain ⟨finish, _, fieldA, fieldB, fieldCount⟩ := encoderFields_linkedTracePublic_count a.place b.place same
  obtain ⟨_, finalA, finalB, lastCount⟩ := encoderFinish_linkedTracePublic_count a.place b.place finish a.restore b.restore
    (a.returns.trans (lr.trans b.returns.symm))
  exact ⟨_, (((firstA.append powA).append fieldA).append finalA),
    (((firstB.append powB).append fieldB).append finalB), by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem encoder_linkedTracePublic {base s t} (a : EncoderPublicInvocation base s) (b : EncoderPublicInvocation base t)
    (sp : s.sp = t.sp) (dst : s.readReg64 .x0 = t.readReg64 .x0)
    (point : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ e, LinkedReplay s e (encodeReturned base s) ∧ LinkedReplay t e (encodeReturned base t) := by
  obtain ⟨e, a', b', _⟩ := encoder_linkedTracePublic_count a b sp dst point lr
  exact ⟨e, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
