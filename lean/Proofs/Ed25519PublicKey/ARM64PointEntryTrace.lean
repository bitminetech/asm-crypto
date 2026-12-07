import Proofs.Ed25519PublicKey.ARM64LinkedPointPath
import Proofs.Ed25519PublicKey.ARM64CallerSaveTrace
import Proofs.Ed25519PublicKey.ARM64SnapshotTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay
  enter_caller reserveLocals)

def pointRightEvents (op : PointOperation) (s : Arm64.State) : List InstructionObservation :=
  match op with
  | .addition => decodedEvents pointSnapshotRight (pointLeft op s)
  | .doubling => []

def pointEntryEvents (op : PointOperation) (s : Arm64.State) : List InstructionObservation :=
  decodedEvents (pointSaveCode op) s ++ decodedEvents captureSetup (pointSaved op s) ++
    decodedEvents pointSnapshotLeft (pointTarget op s) ++
      pointRightEvents op s

private theorem captureEvents_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents captureSetup s = decodedEvents captureSetup t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩, ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem pointSaved_stack (op : PointOperation) (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (pointSaved op s).sp = s.sp - 96#64 - (coreLocals op).zeroExtend 64 := by
  unfold pointSaved pointSaveCode
  rw [enter_caller s _ frame.aligned frame.frameAligned frame.write]
  rfl

structure PointTraceGrants (op : PointOperation) (s : Arm64.State) : Prop where
  frame : SnapshotFrameGrant s
  left : SnapshotSequenceGrant (pointTarget op s) .x1 0
  right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128

private theorem leftSnapshot_shape (op : PointOperation) (s : Arm64.State) :
    snapshotPrefix (pointTarget op s) .x1 0 4 = pointLeft op s :=
  snapshotPrefix_code _ _ _ _

private theorem leftSnapshot_geometry (op : PointOperation) (s : Arm64.State)
    (ready : SnapshotSequenceGrant (pointTarget op s) .x1 0) :
    (pointLeft op s).sp = (pointTarget op s).sp ∧
      (pointLeft op s).readReg64 .x15 = (pointTarget op s).readReg64 .x15 ∧
      (pointLeft op s).readReg64 .x2 = (pointTarget op s).readReg64 .x2 := by
  have shape := leftSnapshot_shape op s
  have a := snapshotPrefix_geometry (pointTarget op s) .x1 0 (.inl rfl) ready 4 (by decide)
  have b := snapshotPrefix_argument (.inl rfl) ready .x2 (.inr rfl) 4 (by decide)
  exact ⟨(congrArg Arm64.State.sp shape).symm.trans a.1,
    (congrArg (fun u : Arm64.State => u.readReg64 .x15) shape).symm.trans a.2.1,
    (congrArg (fun u : Arm64.State => u.readReg64 .x2) shape).symm.trans b⟩

private theorem secondSnapshot_public {s t : Arm64.State} {base : Word}
    (left : PointEntryPlacement .addition base s) (right : PointEntryPlacement .addition base t)
    (a : PointTraceGrants .addition s) (b : PointTraceGrants .addition t)
    (sameSP : (pointTarget .addition s).sp = (pointTarget .addition t).sp)
    (sameDst : (pointTarget .addition s).readReg64 .x15 = (pointTarget .addition t).readReg64 .x15)
    (source : s.readReg64 .x2 = t.readReg64 .x2) :
    decodedEvents pointSnapshotRight (pointLeft .addition s) = decodedEvents pointSnapshotRight (pointLeft .addition t) := by
  have l := leftSnapshot_geometry .addition s a.left
  have r := leftSnapshot_geometry .addition t b.left
  have rhs := (pointTarget_argument .addition s a.frame .x2 (.inr rfl)).trans
    (source.trans (pointTarget_argument .addition t b.frame .x2 (.inr rfl)).symm)
  exact snapshotSequence_tracePublic .x2 128 (.inr rfl) (a.right rfl) (b.right rfl)
    (left.leftPC.trans right.leftPC.symm) (l.1.trans (sameSP.trans r.1.symm))
    (l.2.2.trans (rhs.trans r.2.2.symm)) (l.2.1.trans (sameDst.trans r.2.1.symm)) 4 (by decide)

attribute [local irreducible] pointLeft decodedEvents

private theorem lastSnapshot_public {op base s t} (left : PointEntryPlacement op base s)
    (right : PointEntryPlacement op base t) (a : PointTraceGrants op s) (b : PointTraceGrants op t)
    (sameSP : (pointTarget op s).sp = (pointTarget op t).sp)
    (sameDst : (pointTarget op s).readReg64 .x15 = (pointTarget op t).readReg64 .x15)
    (source : op = .addition → s.readReg64 .x2 = t.readReg64 .x2) :
    pointRightEvents op s = pointRightEvents op t := by
  cases op with
  | doubling => rfl
  | addition => exact secondSnapshot_public left right a b sameSP sameDst (source rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointEntry_tracePublic {op base s t} (left : PointEntryPlacement op base s) (right : PointEntryPlacement op base t)
    (a : PointTraceGrants op s) (b : PointTraceGrants op t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (src : s.readReg64 .x1 = t.readReg64 .x1)
    (second : op = .addition → s.readReg64 .x2 = t.readReg64 .x2) :
    pointEntryEvents op s = pointEntryEvents op t := by
  have head := callerEnter_tracePublic (coreLocals op) pc sp a.frame.aligned b.frame.aligned
    a.frame.frameAligned b.frame.frameAligned a.frame.write b.frame.write
  have sameSaved := (pointSaved_stack op s a.frame).trans
    ((congrArg (fun p => p - 96#64 - (coreLocals op).zeroExtend 64) sp).trans (pointSaved_stack op t b.frame).symm)
  have setup := captureEvents_public (left.savePC.trans right.savePC.symm) sameSaved
  have sameDst := (pointTarget_stack op s a.frame).trans
    ((congrArg (fun p => p - 96#64 - (coreLocals op).zeroExtend 64) sp).trans (pointTarget_stack op t b.frame).symm)
  have sameSP : (pointTarget op s).sp = (pointTarget op t).sp :=
    (capture_sp (pointSaved op s)).trans (sameDst.trans (capture_sp (pointSaved op t)).symm)
  have bothSource := (pointTarget_argument op s a.frame .x1 (.inl rfl)).trans
    (src.trans (pointTarget_argument op t b.frame .x1 (.inl rfl)).symm)
  have first : decodedEvents pointSnapshotLeft (pointTarget op s) = decodedEvents pointSnapshotLeft (pointTarget op t) :=
    snapshotSequence_tracePublic .x1 0 (.inl rfl) a.left b.left (left.argsPC.trans right.argsPC.symm)
      sameSP bothSource sameDst 4 (by decide)
  have last := lastSnapshot_public left right a b sameSP sameDst second
  unfold pointEntryEvents
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append head setup) first) last

private theorem pointFragment_observed {op : PointOperation} {base : Word} {s : Arm64.State}
    {off : Nat} {code : List Arm64.Instr} (forms : checkStraightLine (pointProgram op) off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (pointProgram op base).CodeLoaded s.mem)
    (running : (runDecoded code s).status = .Running) :
    LinkedReplay s (decodedEvents code s) (runDecoded code s) ∧
      (pointProgram op base).CodeLoaded (runDecoded code s).mem := by
  obtain ⟨events, ran⟩ := fragment_replay forms pc loaded running
  have valid := checkStraightLine_permitted forms
  have allowed : code.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i h
    simp [linkedInstruction, List.all_eq_true.mp valid i h]
  exact ⟨ran.decoded_events ▸ LinkedReplay.from ran allowed, ran.keeps_code valid loaded⟩

set_option maxRecDepth 8192 in
theorem pointEntry_linkedObserved {op base s} (place : PointEntryPlacement op base s)
    (entry : s.pc = base) (code : (pointProgram op base).CodeLoaded s.mem) :
    LinkedReplay s (pointEntryEvents op s) (pointOperands op s) := by
  have save := pointFragment_observed (pointFrames_decode op).1 (by simpa using entry) code place.saveLive
  have setup := pointFragment_observed (pointSnapshots_decode op).1 place.savePC save.2 place.argsLive
  have formed : pointLeft op s = runDecoded pointSnapshotLeft (pointTarget op s) := by unfold pointLeft; rfl
  have cpReady : (runDecoded pointSnapshotLeft (pointTarget op s)).status = .Running :=
    (congrArg Arm64.State.status formed).symm.trans place.leftLive
  have cp := pointFragment_observed (pointSnapshots_decode op).2.1 place.argsPC setup.2 cpReady
  have left := (save.1.append setup.1).append cp.1
  cases op with
  | doubling =>
    have exp : pointEntryEvents .doubling s =
        decodedEvents (pointSaveCode .doubling) s ++ decodedEvents captureSetup (pointSaved .doubling s) ++
          decodedEvents pointSnapshotLeft (pointTarget .doubling s) := by simp [pointEntryEvents, pointRightEvents]
    rw [exp]
    unfold pointOperands
    rw [formed]
    exact left
  | addition =>
    have text : (pointProgram .addition base).CodeLoaded (pointLeft .addition s).mem :=
      (congrArg (fun u : Arm64.State => (pointProgram .addition base).CodeLoaded u.mem) formed).symm ▸ cp.2
    have cp2 := pointFragment_observed ((pointSnapshots_decode .addition).2.2 rfl) place.leftPC text place.snapshotsLive
    have front : LinkedReplay s (decodedEvents (pointSaveCode .addition) s ++
        decodedEvents captureSetup (pointSaved .addition s) ++ decodedEvents pointSnapshotLeft (pointTarget .addition s))
        (pointLeft .addition s) := by
      rw [formed]
      exact left
    exact front.append cp2.1

theorem pointReturn_linkedObserved {op base s} (place : PointCorePlacement op base s) :
    LinkedReplay (pointWorked op s) (decodedEvents (pointRestoreCode op) (pointWorked op s)) (pointReturned op s) :=
  (pointFragment_observed (pointFrames_decode op).2 place.retPC place.retText place.returned).1

end Crypto.Ed25519.PublicKey.ARM64
