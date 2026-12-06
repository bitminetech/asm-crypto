import Proofs.Ed25519PublicKey.ARM64PointFieldCall
import Proofs.Ed25519PublicKey.ARM64FieldResults

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (DataArg PointCall PointOperation)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Reference.SHA512Block (Word)

def fieldArgument (p : DataArg) (s : Arm64.State) : Word :=
  match p with
  | .stack off => s.sp + (BitVec.ofNat 12 off).zeroExtend 64
  | .result off => s.readReg64 .x19 + (BitVec.ofNat 12 off).zeroExtend 64

def rightArgument (call : PointCall) (s : Arm64.State) : Word :=
  match call.right with
  | .data p => fieldArgument p s
  | .twiceCoefficient => s.pc + 8#64 + 2744#64

def callArgumentReg (j : Fin 3) : Arm64.Reg := .gpr (BitVec.ofNat 5 j.val)

structure PointArgStep (s out : Arm64.State) (j : Fin 3) (value : Word) : Prop where
  written : out.readReg64 (callArgumentReg j) = value
  preserved : ∀ k : Fin 3, k ≠ j → out.readReg64 (callArgumentReg k) = s.readReg64 (callArgumentReg k)
  sp : out.sp = s.sp
  dst : out.readReg64 .x19 = s.readReg64 .x19
  mem : out.mem = s.mem
  pc : out.pc = s.pc + 4#64
  status : out.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem singleFieldArgument (p : DataArg) (s : Arm64.State) (j : Fin 3) :
    PointArgStep s (runDecoded [prepareAddress p (callArgumentReg j)] s) j (fieldArgument p s) := by
  have fit : j.val < 3 := j.isLt
  cases p with
  | stack off =>
    fin_cases j <;> constructor <;>
      simp (config := {decide := true}) [callArgumentReg, prepareAddress, fieldArgument, runDecoded,
        Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
        Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC]
    all_goals intro k neq; fin_cases k <;> simp_all
  | result off =>
    cases off <;> fin_cases j <;> constructor <;>
      simp (config := {decide := true}) [callArgumentReg, prepareAddress, fieldArgument, runDecoded,
        Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.execLogicalShift,
        Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.readReg64,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC]
    all_goals intro k neq; fin_cases k <;> simp_all

private theorem coefficientArg_effect (s : Arm64.State) :
    PointArgStep s (runDecoded [.adr false .x2 2744#64] s) ⟨2, by decide⟩ (s.pc + 2744#64) := by
  constructor <;> simp (config := {decide := true}) [callArgumentReg, runDecoded, Arm64.execInstWithSvc,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
  intro k neq
  fin_cases k <;> simp_all

private theorem arg_stable (p : DataArg) (s out : Arm64.State) (stack : out.sp = s.sp)
    (result : out.readReg64 .x19 = s.readReg64 .x19) :
    fieldArgument p out = fieldArgument p s := by cases p <;> simp [fieldArgument, stack, result]

structure FieldArgumentView (call : PointCall) (s out : Arm64.State) : Prop where
  destination : out.readReg64 .x0 = fieldArgument call.destination s
  left : out.readReg64 .x1 = fieldArgument call.left s
  right : out.readReg64 .x2 = rightArgument call s
  stack : out.sp = s.sp
  result : out.readReg64 .x19 = s.readReg64 .x19
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 12#64
  status : out.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointArgs_effect (call : PointCall) (s : Arm64.State) :
    FieldArgumentView call s (runDecoded (pointArgs call) s) := by
  let a := runDecoded [prepareAddress call.destination .x0] s
  let b := runDecoded [prepareAddress call.left .x1] a
  let third := match call.right with
    | .data p => prepareAddress p .x2
    | .twiceCoefficient => .adr false .x2 2744#64
  let out := runDecoded [third] b
  have first : PointArgStep s a ⟨0, by decide⟩ (fieldArgument call.destination s) :=
    singleFieldArgument call.destination s ⟨0, by decide⟩
  have second : PointArgStep a b ⟨1, by decide⟩ (fieldArgument call.left a) :=
    singleFieldArgument call.left a ⟨1, by decide⟩
  have argRight : PointArgStep b out ⟨2, by decide⟩
      (match call.right with | .data p => fieldArgument p b | .twiceCoefficient => b.pc + 2744#64) := by
    cases eq : call.right with
    | data p =>
      have path : third = prepareAddress p .x2 := by simp [third, eq]
      rw [show out = runDecoded [prepareAddress p .x2] b by rw [show out = runDecoded [third] b from rfl, path]]
      exact singleFieldArgument p b ⟨2, by decide⟩
    | twiceCoefficient =>
      have path : third = .adr false .x2 2744#64 := by simp [third, eq]
      rw [show out = runDecoded [.adr false .x2 2744#64] b by rw [show out = runDecoded [third] b from rfl, path]]
      exact coefficientArg_effect b
  have view : runDecoded (pointArgs call) s = out := rfl
  rw [view]
  refine ⟨?_, ?_, ?_, argRight.sp.trans (second.sp.trans first.sp), argRight.dst.trans (second.dst.trans first.dst),
    argRight.mem.trans (second.mem.trans first.mem), ?_, argRight.status.trans (second.status.trans first.status)⟩
  · exact (argRight.preserved ⟨0, by decide⟩ (by decide)).trans
      ((second.preserved ⟨0, by decide⟩ (by decide)).trans first.written)
  · exact (argRight.preserved ⟨1, by decide⟩ (by decide)).trans
      (second.written.trans (arg_stable call.left s a first.sp first.dst))
  · have selected := argRight.written
    change out.readReg64 .x2 = _ at selected
    rw [selected]
    unfold rightArgument
    split
    · exact arg_stable _ s b (second.sp.trans first.sp) (second.dst.trans first.dst)
    · rw [show b.pc = _ from second.pc, show a.pc = _ from first.pc]
      simp only [BitVec.add_assoc]
      rfl
  · rw [argRight.pc, show b.pc = _ from second.pc, show a.pc = _ from first.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

end Crypto.Ed25519.PublicKey.ARM64
