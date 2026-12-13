import Proofs.BlsG2Compress.ARMEntry
import Proofs.Poly1305.ARM64Replay

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State Instr)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm call_state checkStraightLine decodeAt routineImage)
open Crypto.ChaCha20.ARM64 (execute)

inductive Callee where
  | affine | toHigh | toLow | signBit
  deriving DecidableEq

def Callee.offset : Callee → Nat
  | .affine => 136
  | .toHigh => 148
  | .toLow => 160
  | .signBit => 172

def Callee.delta : Callee → Int
  | .affine => arm64AffineDelta
  | .toHigh | .toLow => arm64ToBytesDelta
  | .signBit => arm64SignBitDelta

def Callee.arguments : Callee → List Instr
  | .affine => prepareAffine
  | .toHigh => prepareHigh
  | .toLow => prepareLow
  | .signBit => prepareSign

def Callee.first : Callee → State → Word
  | .affine => fun s => s.readReg64 .x19
  | .toHigh => fun s => s.sp + 48#64
  | .toLow => fun s => s.sp
  | .signBit => fun s => s.sp + 96#64

def Callee.second : Callee → State → Word
  | .affine => fun s => s.sp
  | .toHigh => fun s => s.readReg64 .x20
  | .toLow => fun s => s.readReg64 .x20 + 48#64
  | .signBit => fun s => s.sp + 192#64

def call (child : Callee) : Instr :=
  .bl (BitVec.ofInt 64 (child.delta - child.offset))

def loadedProgram := routineImage arm64Instructions

theorem call_sites (child : Callee) :
    checkStraightLine loadedProgram (child.offset - 8) child.arguments = true ∧
      decodeAt loadedProgram child.offset = some (call child) := by
  cases child <;> decide +kernel

structure Prepared (child : Callee) (s t : State) : Prop where
  first : t.readReg64 .x0 = child.first s
  second : t.readReg64 .x1 = child.second s
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  infinity : t.readReg64 .x21 = s.readReg64 .x21
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + 8#64

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
theorem prepare_effect (child : Callee) (s : State) :
    Prepared child s (runDecoded child.arguments s) := by
  cases child <;> constructor <;>
    simp (config := {decide := true}) [Callee.arguments, Callee.first, Callee.second,
      prepareAffine, prepareHigh, prepareLow, prepareSign, addImm, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]

def entered (child : Callee) (s : State) := execute (call child) (runDecoded child.arguments s)

structure Entered (child : Callee) (base : Word) (s t : State) : Prop where
  first : t.readReg64 .x0 = child.first s
  second : t.readReg64 .x1 = child.second s
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  infinity : t.readReg64 .x21 = s.readReg64 .x21
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = base + BitVec.ofInt 64 child.delta
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (child.offset + 4)

set_option maxRecDepth 15000 in
theorem entered_effect (child : Callee) (base : Word) (s : State)
    (here : s.pc = base + BitVec.ofNat 64 (child.offset - 8)) :
    Entered child base s (entered child s) := by
  let args := runDecoded child.arguments s
  have initial := prepare_effect child s
  have callPC : args.pc = base + BitVec.ofNat 64 child.offset := by
    have fit : child.offset - 8 + 8 = child.offset := by cases child <;> decide
    change (runDecoded child.arguments s).pc = _
    rw [initial.pc, here, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
      ← BitVec.ofNat_add, fit]
  have displacement : BitVec.ofNat 64 child.offset + BitVec.ofInt 64 (child.delta - child.offset) =
      BitVec.ofInt 64 child.delta := by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 1
    omega
  unfold entered call
  rw [call_state]
  refine ⟨initial.first, initial.second, initial.input, initial.output, initial.infinity,
    initial.memory, initial.stack, initial.live, ?_, ?_⟩
  · change args.pc + _ = _
    rw [callPC, BitVec.add_assoc, displacement]
  · change ((args.writeReg64 .lr (args.pc + 4#64))).readReg64 .lr = _
    simp (config := {decide := true}) [State.writeReg64, State.readReg64, State.readReg,
      Arm64.RegFile.read, Arm64.RegFile.write, callPC, BitVec.add_assoc,
      ← show BitVec.ofNat 64 4 = 4#64 from rfl, ← BitVec.ofNat_add]

end Crypto.BlsG2Compress.ARM64
