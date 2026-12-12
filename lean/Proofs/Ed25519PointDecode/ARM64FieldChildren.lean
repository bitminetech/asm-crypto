import Proofs.Ed25519PointDecode.ARM64FieldFrames
import Proofs.Ed25519PointAdd.ARM64FieldReplay
import Proofs.Ed25519Freeze.ARM64Ambient
import Proofs.Ed25519FePow.ARM64FreshAmbient

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported (runDecoded ModeledCPUABI InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted)
open Crypto.ARM64.Linked (replay_linked)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)
open Crypto.Ed25519.PointDouble.ARM64 (stationaryReplay keepsCell)
open Crypto.Ed25519.PointEncode.ARM64 (multiplyAllScalar freezeAllScalar)

def enterField (i : Fin fieldStages.size) (s : State) : State :=
  runDecoded ((stageAt i).arguments ++ [(stageAt i).callInstruction]) s

structure ChildABI (before entered after : State) (link : BitVec 64) : Prop where
  returns : after.pc = link
  running : after.status = .Running
  success : after.readReg64 .x0 = 0#64
  stack : after.sp = before.sp
  output : after.readReg64 .x19 = before.readReg64 .x19
  sign : after.readReg64 .x20 = before.readReg64 .x20
  root : after.readReg64 .x21 = before.readReg64 .x21
  abi : ModeledCPUABI entered after

private theorem ChildABI.ofStage {base : BitVec 64} {stage : FieldStage} {before entered out : State}
    (entry : FieldCallEntry base stage before entered) (abi : ModeledCPUABI entered out)
    (pc : out.pc = entered.readReg64 .lr) (status : out.status = .Running)
    (result : out.readReg64 .x0 = 0#64) :
    ChildABI before entered out (base + BitVec.ofNat 64 (stage.callPC + 4)) := by
  exact ⟨pc.trans entry.link, status, result, abi.stack.trans entry.stack,
    (abi.x18_to_x30 ⟨19, by decide⟩ (by decide)).trans entry.output,
    (abi.x18_to_x30 ⟨20, by decide⟩ (by decide)).trans entry.sign,
    (abi.x18_to_x30 ⟨21, by decide⟩ (by decide)).trans entry.selected, abi⟩


theorem multiplyStage_framed (i : Fin fieldStages.size) (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (loaded : (program base).CodeLoaded s.cpu.mem) (live : s.cpu.status = .Running)
    (child : Crypto.Ed25519.FeMul.ARM64.Standard.Invocation (base + BitVec.ofNat 64 mulOffset))
    (linked : child.cpu = enterField i s.cpu) :
    ∃ out front body,
      FramedReplay (program base) s ((stageAt i).arguments ++ [(stageAt i).callInstruction]) front
        ⟨child.cpu, s.fpcr⟩ ∧
      FramedReplay (Crypto.Ed25519.FeMul.ARM64.image (base + BitVec.ofNat 64 mulOffset)) ⟨child.cpu, s.fpcr⟩
        Crypto.Ed25519.FeMul.ARM64.program body ⟨out, s.fpcr⟩ ∧
      Crypto.Ed25519.FeMul.ARM64.Standard.Result child out ∧
      ChildABI s.cpu child.cpu out (base + BitVec.ofNat 64 ((stageAt i).callPC + 4)) ∧
      ∀ p, ¬(Crypto.Ed25519.FeMul.ARM64.mulScope (base + BitVec.ofNat 64 mulOffset) child.cpu).exclusive p →
        out.mem.cells p = s.cpu.mem.cells p := by
  obtain ⟨front, frontRan, entry⟩ := fieldStage_framed i base s pc loaded live
  change FramedReplay _ _ _ _ ⟨enterField i s.cpu, s.fpcr⟩ at frontRan
  change FieldCallEntry base (stageAt i) s.cpu (enterField i s.cpu) at entry
  rw [← linked] at frontRan entry
  obtain ⟨out, body, serial, scheduled, _, result, owned⟩ :=
    Crypto.Ed25519.FeMul.ARM64.Standard.scheduledMul child (stationary (Crypto.Ed25519.FeMul.ARM64.mulScope _ child.cpu))
  have native := (stationaryReplay serial scheduled rfl).symm ▸ serial
  have bodyRan := framedReplay native (multiplyAllScalar _) s.fpcr
  have abi := ChildABI.ofStage entry result.abi result.returns result.live result.status
  have framePath := replay_linked (imageAt := fun _ : Unit => Crypto.Ed25519.FeMul.ARM64.image (base + BitVec.ofNat 64 mulOffset))
    (routine := ()) native (checkStraightLine_permitted Crypto.Ed25519.FeMul.ARM64.image_decodes)
  exact ⟨out, front, body, frontRan, bodyRan, result, abi, fun p away =>
    (keepsCell framePath owned p away).trans (congrArg (·.cells p) entry.memory)⟩


theorem addStage_framed (i : Fin fieldStages.size) (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (loaded : (program base).CodeLoaded s.cpu.mem) (live : s.cpu.status = .Running)
    (child : Crypto.Ed25519.Add.ARM64.Standard.Invocation (base + BitVec.ofNat 64 addOffset))
    (linked : child.cpu = enterField i s.cpu) :
    ∃ out front body,
      FramedReplay (program base) s ((stageAt i).arguments ++ [(stageAt i).callInstruction]) front
        ⟨child.cpu, s.fpcr⟩ ∧
      FramedReplay (Crypto.Ed25519.Add.ARM64.image (base + BitVec.ofNat 64 addOffset)) ⟨child.cpu, s.fpcr⟩
        Crypto.Ed25519.Add.ARM64.program body ⟨out, s.fpcr⟩ ∧
      Crypto.Ed25519.Add.ARM64.Standard.Result child out ∧
      ChildABI s.cpu child.cpu out (base + BitVec.ofNat 64 ((stageAt i).callPC + 4)) ∧
      ∀ p, ¬(Crypto.Ed25519.Add.ARM64.Standard.addScope (base + BitVec.ofNat 64 addOffset) child.cpu).exclusive p →
        out.mem.cells p = s.cpu.mem.cells p := by
  obtain ⟨front, frontRan, entry⟩ := fieldStage_framed i base s pc loaded live
  change FramedReplay _ _ _ _ ⟨enterField i s.cpu, s.fpcr⟩ at frontRan
  change FieldCallEntry base (stageAt i) s.cpu (enterField i s.cpu) at entry
  rw [← linked] at frontRan entry
  obtain ⟨out, body, serial, scheduled, _, result, owned⟩ :=
    Crypto.Ed25519.Add.ARM64.Standard.scheduledAdd child (stationary (Crypto.Ed25519.Add.ARM64.Standard.addScope _ child.cpu))
  have native := (stationaryReplay serial scheduled rfl).symm ▸ serial
  have bodyRan := framedReplay native (addAllScalar _) s.fpcr
  have abi := ChildABI.ofStage entry result.abi result.returns result.live result.status
  have framePath := replay_linked (imageAt := fun _ : Unit => Crypto.Ed25519.Add.ARM64.image (base + BitVec.ofNat 64 addOffset))
    (routine := ()) native (checkStraightLine_permitted Crypto.Ed25519.Add.ARM64.image_decodes)
  exact ⟨out, front, body, frontRan, bodyRan, result, abi, fun p away =>
    (keepsCell framePath owned p away).trans (congrArg (·.cells p) entry.memory)⟩


theorem subtractStage_framed (i : Fin fieldStages.size) (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (loaded : (program base).CodeLoaded s.cpu.mem) (live : s.cpu.status = .Running)
    (child : Crypto.Ed25519.Sub.ARM64.Standard.Invocation (base + BitVec.ofNat 64 subOffset))
    (linked : child.cpu = enterField i s.cpu) :
    ∃ out front body,
      FramedReplay (program base) s ((stageAt i).arguments ++ [(stageAt i).callInstruction]) front
        ⟨child.cpu, s.fpcr⟩ ∧
      FramedReplay (Crypto.Ed25519.Sub.ARM64.image (base + BitVec.ofNat 64 subOffset)) ⟨child.cpu, s.fpcr⟩
        Crypto.Ed25519.Sub.ARM64.program body ⟨out, s.fpcr⟩ ∧
      Crypto.Ed25519.Sub.ARM64.Standard.Result child out ∧
      ChildABI s.cpu child.cpu out (base + BitVec.ofNat 64 ((stageAt i).callPC + 4)) ∧
      ∀ p, ¬(Crypto.Ed25519.Sub.ARM64.Standard.subScope (base + BitVec.ofNat 64 subOffset) child.cpu).exclusive p →
        out.mem.cells p = s.cpu.mem.cells p := by
  obtain ⟨front, frontRan, entry⟩ := fieldStage_framed i base s pc loaded live
  change FramedReplay _ _ _ _ ⟨enterField i s.cpu, s.fpcr⟩ at frontRan
  change FieldCallEntry base (stageAt i) s.cpu (enterField i s.cpu) at entry
  rw [← linked] at frontRan entry
  obtain ⟨out, body, serial, scheduled, _, result, owned⟩ :=
    Crypto.Ed25519.Sub.ARM64.Standard.scheduledSub child (stationary (Crypto.Ed25519.Sub.ARM64.Standard.subScope _ child.cpu))
  have native := (stationaryReplay serial scheduled rfl).symm ▸ serial
  have bodyRan := framedReplay native (subtractAllScalar _) s.fpcr
  have abi := ChildABI.ofStage entry result.abi result.returns result.live result.status
  have framePath := replay_linked (imageAt := fun _ : Unit => Crypto.Ed25519.Sub.ARM64.image (base + BitVec.ofNat 64 subOffset))
    (routine := ()) native (checkStraightLine_permitted Crypto.Ed25519.Sub.ARM64.image_decodes)
  exact ⟨out, front, body, frontRan, bodyRan, result, abi, fun p away =>
    (keepsCell framePath owned p away).trans (congrArg (·.cells p) entry.memory)⟩


theorem freezeStage_framed (i : Fin fieldStages.size) (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (loaded : (program base).CodeLoaded s.cpu.mem) (live : s.cpu.status = .Running)
    (child : Crypto.Ed25519.Freeze.ARM64.Standard.Invocation (base + BitVec.ofNat 64 freezeOffset))
    (linked : child.cpu = enterField i s.cpu) :
    ∃ out front body,
      FramedReplay (program base) s ((stageAt i).arguments ++ [(stageAt i).callInstruction]) front
        ⟨child.cpu, s.fpcr⟩ ∧
      FramedReplay (Crypto.Ed25519.Freeze.ARM64.image (base + BitVec.ofNat 64 freezeOffset)) ⟨child.cpu, s.fpcr⟩
        Crypto.Ed25519.Freeze.ARM64.program body ⟨out, s.fpcr⟩ ∧
      Crypto.Ed25519.Freeze.ARM64.Standard.Result child out ∧
      ChildABI s.cpu child.cpu out (base + BitVec.ofNat 64 ((stageAt i).callPC + 4)) ∧
      ∀ p, ¬(Crypto.Ed25519.Freeze.ARM64.Standard.freezeScope (base + BitVec.ofNat 64 freezeOffset) child.cpu).exclusive p →
        out.mem.cells p = s.cpu.mem.cells p := by
  obtain ⟨front, frontRan, entry⟩ := fieldStage_framed i base s pc loaded live
  change FramedReplay _ _ _ _ ⟨enterField i s.cpu, s.fpcr⟩ at frontRan
  change FieldCallEntry base (stageAt i) s.cpu (enterField i s.cpu) at entry
  rw [← linked] at frontRan entry
  obtain ⟨out, body, serial, scheduled, _, result, owned⟩ :=
    Crypto.Ed25519.Freeze.ARM64.Standard.scheduledFreeze child
      (stationary (Crypto.Ed25519.Freeze.ARM64.Standard.freezeScope _ child.cpu))
  have native := (stationaryReplay serial scheduled rfl).symm ▸ serial
  have bodyRan := framedReplay native (freezeAllScalar _) s.fpcr
  have abi := ChildABI.ofStage entry result.abi result.returns result.live result.status
  have framePath := replay_linked
    (imageAt := fun _ : Unit => Crypto.Ed25519.Freeze.ARM64.image (base + BitVec.ofNat 64 freezeOffset))
    (routine := ()) native (checkStraightLine_permitted Crypto.Ed25519.Freeze.ARM64.image_decodes)
  exact ⟨out, front, body, frontRan, bodyRan, result, abi, fun p away =>
    (keepsCell framePath owned p away).trans (congrArg (·.cells p) entry.memory)⟩



open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule Operation)
open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar scalarOfFetch scalarFPCRNeutral powerAllScalar)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (instructionObservation)

inductive FramedLinked {Image : Type} (images : Image → Program) :
    FramedCPU → List InstructionObservation → FramedCPU → Prop where
  | nil (s : FramedCPU) (live : s.cpu.status = .Running) : FramedLinked images s [] s
  | step {s out : FramedCPU} {op : Instr} {routine : Image} {events : List InstructionObservation}
      (allowed : Operation op) (live : s.cpu.status = .Running)
      (declared : (images routine).fetch s.cpu.pc = some op)
      (fetched : (images routine).fetchMem s.cpu.mem s.cpu.pc = some op)
      (neutral : scalarFPCRNeutral op = true)
      (tail : FramedLinked images ⟨execute op s.cpu, s.fpcr⟩ events out) :
    FramedLinked images s (instructionObservation op s.cpu :: events) out

theorem FramedLinked.frames {Image : Type} {images : Image → Program}
    {s out : FramedCPU} {events : List InstructionObservation}
    (path : FramedLinked images s events out) : out.fpcr = s.fpcr := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact ih

theorem frameLinked {Image : Type} {images : Image → Program} {s out : State}
    {events : List InstructionObservation} (path : LinkedExecution images s events out)
    (scalar : ∀ i, allFetchesScalar (images i) = true) (fpcr : BitVec 32) :
    FramedLinked images ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction path with
  | nil s live => exact .nil _ live
  | step allowed live declared fetched _ ih => exact .step allowed live declared fetched (scalarOfFetch (scalar _) declared) ih

private theorem stationaryLinked {Image : Type} {images : Image → Program} {scope : BorrowScope}
    {tick : Nat} {s out : State} {events : List InstructionObservation}
    (path : LinkedSchedule images (stationary scope) tick s events out) (live : out.status = .Running) :
    LinkedExecution images s events out := by
  induction path with
  | nil _ s => exact .nil s live
  | step allowed running site fetched _ _ _ ih => exact .step allowed running site fetched (ih live)

namespace Pow
open Crypto.Ed25519.FePow.ARM64

theorem stage_framed (i : Fin fieldStages.size) (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (loaded : (program base).CodeLoaded s.cpu.mem) (live : s.cpu.status = .Running)
    (child : Call (base + BitVec.ofNat 64 powOffset))
    (linked : child.cpu = enterField i s.cpu) :
    ∃ out front body,
      FramedReplay (program base) s ((stageAt i).arguments ++ [(stageAt i).callInstruction]) front
        ⟨child.cpu, s.fpcr⟩ ∧
      FramedLinked (imageAt (base + BitVec.ofNat 64 powOffset)) ⟨child.cpu, s.fpcr⟩ body ⟨out, s.fpcr⟩ ∧
      body.length ≤ instructionBound ∧ ScheduledResult child out ∧
      ChildABI s.cpu child.cpu out (base + BitVec.ofNat 64 ((stageAt i).callPC + 4)) ∧
      ∀ p, ¬(borrow (base + BitVec.ofNat 64 powOffset) child.cpu).exclusive p →
        out.mem.cells p = s.cpu.mem.cells p := by
  obtain ⟨front, frontRan, entry⟩ := fieldStage_framed i base s pc loaded live
  change FramedReplay _ _ _ _ ⟨enterField i s.cpu, s.fpcr⟩ at frontRan
  change FieldCallEntry base (stageAt i) s.cpu (enterField i s.cpu) at entry
  rw [← linked] at frontRan entry
  obtain ⟨out, body, scheduled, bodyCount, result, owned⟩ :=
    ambient_result child (stationary (borrow _ child.cpu))
  have native := stationaryLinked scheduled result.active
  have scalar (routine : Routine) : allFetchesScalar (imageAt (base + BitVec.ofNat 64 powOffset) routine) = true := by
    cases routine
    · exact powerAllScalar _
    · exact multiplyAllScalar _
  have bodyRan := frameLinked native scalar s.fpcr
  have abi := ChildABI.ofStage entry result.abi result.returns result.active result.success
  exact ⟨out, front, body, frontRan, bodyRan, bodyCount, result, abi, fun p away =>
    (keepsCell native owned p away).trans (congrArg (·.cells p) entry.memory)⟩

end Pow


end Crypto.Ed25519.PointDecode.ARM64
