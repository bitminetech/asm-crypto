import Proofs.Ed25519PointDecode.ARM64Code
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (decodeAt checkStraightLine checkStraightLine_permitted
  fragment_replay Replay run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (runDecoded)

inductive FieldOperation where
  | mul | add | sub | pow | freeze
  deriving DecidableEq

def FieldOperation.offset : FieldOperation → Nat
  | .mul => mulOffset
  | .add => addOffset
  | .sub => subOffset
  | .pow => powOffset
  | .freeze => freezeOffset

inductive Argument where
  | register (source : Reg)
  | pointer (source : Reg) (offset : Nat)
  | literal (offset : Nat)
  deriving DecidableEq

def Argument.code (dst : Reg) (pc : Nat) : Argument → Instr
  | .register src => .logicalShift .W64 .ORR dst .xzr src .LSL 0
  | .pointer src offset => .addSubImm .W64 .ADD dst src (BitVec.ofNat 12 offset) false
  | .literal offset => .adr false dst (BitVec.ofNat 64 offset - BitVec.ofNat 64 pc)

def Argument.address (base : BitVec 64) (s : State) : Argument → BitVec 64
  | .register src => s.readReg64 src
  | .pointer src offset => s.readReg64 src + BitVec.ofNat 64 offset
  | .literal offset => base + BitVec.ofNat 64 offset

structure FieldStage where
  startPC : Nat
  callPC : Nat
  operation : FieldOperation
  args : List (Reg × Argument)

def FieldStage.arguments (s : FieldStage) : List Instr :=
  s.args.zipIdx |>.map (fun (arg, i) => arg.2.code arg.1 (s.startPC + 4 * i))

def FieldStage.displacement (s : FieldStage) : BitVec 64 :=
  BitVec.ofNat 64 s.operation.offset - BitVec.ofNat 64 s.callPC

def FieldStage.callInstruction (s : FieldStage) : Instr := .bl s.displacement

def fieldStages : Array FieldStage := #[
  ⟨128, 140, .mul, [(.x0, .pointer .sp 0), (.x1, .pointer .sp 0), (.x2, .pointer .sp 32)]⟩,
  ⟨144, 156, .mul, [(.x2, .pointer .sp 96), (.x0, .pointer .sp 32), (.x1, .literal coefficientOffset)]⟩,
  ⟨160, 172, .add, [(.x0, .pointer .sp 96), (.x1, .pointer .sp 320), (.x2, .pointer .sp 64)]⟩,
  ⟨176, 188, .sub, [(.x0, .pointer .sp 32), (.x1, .pointer .sp 320), (.x2, .pointer .sp 96)]⟩,
  ⟨192, 204, .mul, [(.x0, .pointer .sp 64), (.x1, .pointer .sp 64), (.x2, .pointer .sp 32)]⟩,
  ⟨208, 220, .mul, [(.x0, .pointer .sp 32), (.x1, .pointer .sp 64), (.x2, .pointer .sp 128)]⟩,
  ⟨224, 236, .mul, [(.x0, .pointer .sp 128), (.x1, .pointer .sp 128), (.x2, .pointer .sp 32)]⟩,
  ⟨240, 252, .mul, [(.x0, .pointer .sp 32), (.x1, .pointer .sp 64), (.x2, .pointer .sp 256)]⟩,
  ⟨256, 268, .mul, [(.x0, .pointer .sp 96), (.x1, .pointer .sp 256), (.x2, .pointer .sp 192)]⟩,
  ⟨272, 284, .pow, [(.x0, .pointer .sp 192), (.x1, .literal exponentOffset), (.x2, .pointer .sp 256)]⟩,
  ⟨288, 300, .mul, [(.x0, .pointer .sp 96), (.x1, .pointer .sp 128), (.x2, .pointer .sp 160)]⟩,
  ⟨304, 316, .mul, [(.x0, .pointer .sp 160), (.x1, .pointer .sp 256), (.x2, .pointer .sp 32)]⟩,
  ⟨320, 332, .mul, [(.x0, .pointer .sp 32), (.x1, .pointer .sp 32), (.x2, .pointer .sp 224)]⟩,
  ⟨336, 348, .mul, [(.x0, .pointer .sp 224), (.x1, .pointer .sp 64), (.x2, .pointer .sp 256)]⟩,
  ⟨352, 360, .freeze, [(.x0, .pointer .sp 256), (.x1, .pointer .sp 224)]⟩,
  ⟨364, 372, .freeze, [(.x0, .pointer .sp 96), (.x1, .pointer .sp 128)]⟩,
  ⟨376, 388, .sub, [(.x0, .pointer .sp 288), (.x1, .pointer .sp 128), (.x2, .pointer .sp 256)]⟩,
  ⟨392, 400, .freeze, [(.x0, .pointer .sp 256), (.x1, .pointer .sp 192)]⟩,
  ⟨512, 524, .mul, [(.x2, .pointer .sp 160), (.x0, .pointer .sp 32), (.x1, .literal sqrtMinusOneOffset)]⟩,
  ⟨532, 540, .freeze, [(.x0, .register .x21), (.x1, .pointer .sp 96)]⟩,
  ⟨592, 604, .sub, [(.x0, .pointer .sp 288), (.x1, .pointer .sp 96), (.x2, .pointer .sp 160)]⟩,
  ⟨608, 616, .freeze, [(.x0, .pointer .sp 160), (.x1, .pointer .sp 96)]⟩,
  ⟨688, 700, .mul, [(.x2, .pointer .x19 96), (.x0, .pointer .sp 96), (.x1, .pointer .sp 0)]⟩]

def stageAt (i : Fin fieldStages.size) : FieldStage := fieldStages[i]

set_option maxRecDepth 16000 in
theorem fieldStages_decoded :
    ∀ i : Fin fieldStages.size,
      let stage := stageAt i
      stage.callPC = stage.startPC + 4 * stage.args.length ∧
      ((List.range stage.args.length).mapM fun j => decodeAt program (stage.startPC + 4 * j)) =
        some stage.arguments ∧
      decodeAt program stage.callPC = some stage.callInstruction := by
  decide +kernel

structure FieldCallEntry (base : BitVec 64) (stage : FieldStage) (before entered : State) : Prop where
  arguments : stage.args.map (fun arg => entered.readReg64 arg.1) =
    stage.args.map (fun arg => arg.2.address base before)
  pc : entered.pc = base + BitVec.ofNat 64 stage.operation.offset
  link : entered.readReg64 .lr = base + BitVec.ofNat 64 (stage.callPC + 4)
  stack : entered.sp = before.sp
  output : entered.readReg64 .x19 = before.readReg64 .x19
  sign : entered.readReg64 .x20 = before.readReg64 .x20
  selected : entered.readReg64 .x21 = before.readReg64 .x21
  memory : entered.mem = before.mem
  status : entered.status = before.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem fieldStage_arguments_effect (i : Fin fieldStages.size) (base : BitVec 64) (s : State)
    (atStage : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) :
    let stage := stageAt i
    FieldCallEntry base stage s (runDecoded (stage.arguments ++ [stage.callInstruction]) s) := by
  fin_cases i <;> constructor <;>
    simp (config := {decide := true}) [stageAt, fieldStages, FieldStage.arguments, FieldStage.callInstruction,
      FieldStage.displacement, List.zipIdx, FieldOperation.offset, Argument.address, Argument.code, runDecoded,
      execInstWithSvc, execAddSubImm, execLogicalShift, evalLogical, shiftVal, shift64, evalAddSub,
      State.readReg, State.writeReg, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Crypto.ARM64.Imported.addWithCarry64_add,
      Reg.x0, Reg.x1, Reg.x2, Reg.x19, Reg.x21,
      addOffset, subOffset, mulOffset, freezeOffset, powOffset, coefficientOffset, exponentOffset,
      sqrtMinusOneOffset, BitVec.add_assoc] at atStage ⊢
  all_goals try rw [atStage]
  all_goals simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxRecDepth 16000 in
private theorem fieldStage_certificates :
    ∀ i : Fin fieldStages.size, let stage := stageAt i
      checkStraightLine program stage.startPC stage.arguments = true ∧ stage.callPC < 2 ^ 64 := by
  decide +kernel

theorem fieldStage_replays (i : Fin fieldStages.size) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) :
    let stage := stageAt i
    let code := stage.arguments ++ [stage.callInstruction]
    ∃ events, Replay (program base) s code events (runDecoded code s) ∧
      FieldCallEntry base stage s (runDecoded code s) := by
  let stage := stageAt i
  let ready := runDecoded stage.arguments s
  let entered := execute stage.callInstruction ready
  have result := fieldStage_arguments_effect i base s pc
  have same : runDecoded (stage.arguments ++ [stage.callInstruction]) s = entered := by
    rw [run_append]
    rfl
  have state : entered = (ready.writeReg64 .lr (ready.pc + 4#64)).setPC
      (ready.pc + stage.displacement) := rfl
  have readyLive : ready.status = .Running := by
    have status := result.status
    rw [same, state] at status
    exact status.trans live
  have atCall : ready.pc = base + BitVec.ofNat 64 stage.callPC := by
    have link := result.link
    rw [same, state] at link
    have linkPC : ready.pc + 4#64 = base + BitVec.ofNat 64 (stage.callPC + 4) := by
      simpa (config := {decide := true}) [State.setPC, State.writeReg64, State.writeReg,
        State.readReg64, State.readReg, RegFile.read, RegFile.write] using link
    rw [BitVec.ofNat_add] at linkPC
    bv_omega
  obtain ⟨checked, fits⟩ := fieldStage_certificates i
  obtain ⟨front, ran⟩ := fragment_replay checked pc loaded readyLive
  have relative : (ready.pc - base).toNat = stage.callPC := by
    rw [atCall, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (program base).fetch ready.pc = some stage.callInstruction := by
    change ((program base).readWordOff (ready.pc - base).toNat).bind Arm64.decode = _
    rw [relative]
    exact (fieldStages_decoded i).2.2
  have actual := Crypto.ARM64.Imported.loaded_fetch_of_fetch
    (ran.keeps_code (checkStraightLine_permitted checked) loaded) declared
  have call : Replay (program base) ready [stage.callInstruction]
      [Crypto.ARM64.Imported.instructionObservation stage.callInstruction ready] entered :=
    .step readyLive declared actual (.nil _ (by change entered.status = .Running; rw [state]; exact readyLive))
  exact ⟨_, same ▸ ran.append call, result⟩

end Crypto.Ed25519.PointDecode.ARM64
