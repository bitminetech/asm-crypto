import Proofs.Ed25519PublicKey.ARM64EncoderFieldSequenceTrace
import Proofs.Ed25519PublicKey.ARM64EncoderRestoreGrants
import Proofs.Ed25519PublicKey.ARM64CallerReturnTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay leave_caller)
open Crypto.Reference.SHA512Block (Word)

private def encoderFinishEvents (pc sp dst : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, sp + 32#64, 8⟩]⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, sp + 64#64, 8⟩, ⟨false, sp + 72#64, 8⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨false, sp + 80#64, 8⟩, ⟨false, sp + 88#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, [⟨true, dst, 8⟩, ⟨true, dst + 8#64, 8⟩]⟩,
    ⟨pc + 20#64, pc + 24#64, sp, sp, [⟨true, dst + 16#64, 8⟩, ⟨true, dst + 24#64, 8⟩]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem encodeFinish_observes (s : Arm64.State) (a : EncodeFinishAccess s) :
    decodedEvents encodeFinishCode s = encoderFinishEvents s.pc s.sp (s.readReg64 .x19) := by
  have aligned := a.aligned
  unfold Arm64.State.spAligned at aligned
  have y0 := a.y 0
  have y1 := a.y 1
  have y2 := a.y 2
  have y3 := a.y 3
  have w0 := a.output 0
  have w1 := a.output 1
  have w2 := a.output 2
  have w3 := a.output 3
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at y0 y1 y2 y3 w0 w1 w2 w3
  simp (config := {decide := true}) [decodedEvents, encoderFinishEvents, instructionObservation, dataAccesses,
    encodeFinishCode, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp, Arm64.execStp,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode,
    Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, aligned, a.sign, y0, y1, y2, y3, w0, w1, w2, w3,
    BitVec.add_assoc]

private theorem finish_tracePublic {s t : Arm64.State} (a : EncodeFinishAccess s) (b : EncodeFinishAccess t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dst : s.readReg64 .x19 = t.readReg64 .x19) :
    decodedEvents encodeFinishCode s = decodedEvents encodeFinishCode t := by
  rw [encodeFinish_observes s a, encodeFinish_observes t b, pc, sp, dst]

theorem encoderFragment_observed {base : Word} {s : Arm64.State}
    {off : Nat} {code : List Arm64.Instr} (forms : checkStraightLine encodeProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (encodeProgram base).CodeLoaded s.mem)
    (running : (runDecoded code s).status = .Running) :
    LinkedReplay s (decodedEvents code s) (runDecoded code s) ∧
      (encodeProgram base).CodeLoaded (runDecoded code s).mem := by
  obtain ⟨_, ran⟩ := fragment_replay forms pc loaded running
  have valid := checkStraightLine_permitted forms
  have allowed : code.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i h
    simp [linkedInstruction, List.all_eq_true.mp valid i h]
  exact ⟨ran.decoded_events ▸ LinkedReplay.from ran allowed, ran.keeps_code valid loaded⟩

private theorem encoderStore_pc {base s} (a : PointEncodePlacement base s) :
    (encodeStored base s).pc = base + 136#64 := by
  have actual := encodeFinish_effect (encCanonY base s) a.finish
  rw [show (encodeStored base s).pc = _ from actual.pc, a.finishPC, BitVec.add_assoc]
  rfl

private theorem encoderEnd_observed {base s} (a : PointEncodePlacement base s) :
    LinkedReplay (encCanonY base s)
      (decodedEvents encodeFinishCode (encCanonY base s) ++ decodedEvents encodeRestore (encodeStored base s))
      (encodeReturned base s) := by
  have d := encode_decodes
  have effect := encodeFinish_effect (encCanonY base s) a.finish
  have first := encoderFragment_observed d.2.2.2.2.2.2.2.2.2.2.2.1 a.finishPC a.finishText
    (effect.status.trans a.finishLive)
  have last := encoderFragment_observed d.2.2.2.2.2.2.2.2.2.2.2.2 (encoderStore_pc a) first.2 a.returned
  exact first.1.append last.1

private theorem encoderRestore_pc (s : Arm64.State) (a : EncoderRestoreAccess s) :
    (runDecoded encodeRestore s).pc = s.mem.read64 (s.sp + 96#64 + 8#64) :=
  congrArg Arm64.State.pc (leave_caller s 96#12 a.aligned a.read)

set_option maxRecDepth 8192 in
theorem encoderFinish_linkedTracePublic_count {base s t} (a : PointEncodePlacement base s) (b : PointEncodePlacement base t)
    (c : EncoderPublicPointers (encCanonY base s) (encCanonY base t))
    (accessS : EncoderRestoreAccess (encodeStored base s)) (accessT : EncoderRestoreAccess (encodeStored base t))
    (ret : (encodeReturned base s).pc = (encodeReturned base t).pc) :
    ∃ e, LinkedReplay (encCanonY base s) e (encodeReturned base s) ∧
      LinkedReplay (encCanonY base t) e (encodeReturned base t) ∧ e.length ≤ 128 := by
  have first := finish_tracePublic a.finish b.finish (a.finishPC.trans b.finishPC.symm) c.stack c.output
  have outS := encodeFinish_effect (encCanonY base s) a.finish
  have outT := encodeFinish_effect (encCanonY base t) b.finish
  have stack : (encodeStored base s).sp = (encodeStored base t).sp := outS.stack.trans (c.stack.trans outT.stack.symm)
  have links := (encoderRestore_pc _ accessS).symm.trans (ret.trans (encoderRestore_pc _ accessT))
  have last := callerLeave_tracePublic 96 ((encoderStore_pc a).trans (encoderStore_pc b).symm) stack
    accessS.aligned accessT.aligned accessS.read accessT.read links
  have same : decodedEvents encodeFinishCode (encCanonY base s) ++ decodedEvents encodeRestore (encodeStored base s) =
      decodedEvents encodeFinishCode (encCanonY base t) ++ decodedEvents encodeRestore (encodeStored base t) :=
    congrArg₂ List.append first last
  exact ⟨_, encoderEnd_observed a, same.symm ▸ encoderEnd_observed b,
    by simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem encoderFinish_linkedTracePublic {base s t} (a : PointEncodePlacement base s) (b : PointEncodePlacement base t)
    (c : EncoderPublicPointers (encCanonY base s) (encCanonY base t))
    (accessS : EncoderRestoreAccess (encodeStored base s)) (accessT : EncoderRestoreAccess (encodeStored base t))
    (ret : (encodeReturned base s).pc = (encodeReturned base t).pc) :
    ∃ e, LinkedReplay (encCanonY base s) e (encodeReturned base s) ∧
      LinkedReplay (encCanonY base t) e (encodeReturned base t) := by
  obtain ⟨e, a', b', _⟩ := encoderFinish_linkedTracePublic_count a b c accessS accessT ret
  exact ⟨e, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
