import Proofs.Secp256k1LiftX.ARMLayout
import Proofs.P256PointLoad.ARMCoordinates
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.ChaCha20.KernelBV

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (callerEnter callerLeave)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd (Words)

set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

private def move (dest src : Reg) : Instr := .logicalShift .W64 .ORR dest .xzr src .LSL 0

def enter : List Instr := callerEnter 192

def setup : List Instr :=
  [move .x19 .x1, move .x20 .x0, .adr false .x28 3848#64, .moveWide .W64 .MOVZ .x0 5 0]

def testTag : List Instr :=
  [.ldr .W32 .B8 false .x21 (.Offset .x20 0),
   .addSubImm .W32 .SUB .x9 .x21 2 false, .addSubImm .W32 .SUBS .xzr .x9 1 false,
   .bCond .HI 384#64]

def coordinateAddress (off : BitVec 12) : Instr := .addSubImm .W64 .ADD .x15 .x20 off false

def readModulus : List Instr :=
  [.ldp .W64 false .x13 .x14 (.Offset .x28 0), .ldp .W64 false .x15 .x16 (.Offset .x28 16)]

def xReject : Instr := .bCond .CS 328#64

def leave : List Instr := callerLeave 192

private def decodedSlice (i count : Nat) :=
  ((LiftXImage.ARM64.instructions.drop i).take count).mapM Crypto.Keccak256.ARM64.decodeChunk

theorem entry_images :
    decodedSlice 0 8 = some enter ∧ decodedSlice 8 4 = some setup ∧
    decodedSlice 12 4 = some testTag ∧ decodedSlice 16 1 = some [coordinateAddress 1] ∧
    decodedSlice 23 2 = some readModulus ∧ decodedSlice 29 1 = some [xReject] ∧
    decodedSlice 111 8 = some leave := by decide +kernel

structure Setup (s t : State) : Prop where
  output : t.readReg64 .x19 = s.readReg64 .x1
  input : t.readReg64 .x20 = s.readReg64 .x0
  modulus : t.readReg64 .x28 = s.pc + 3856#64
  statusCode : t.readReg64 .x0 = 5#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 16#64
  running : t.status = s.status

theorem setup_effect (s : State) : Setup s (runDecoded setup s) := by
  constructor <;> simp (config := {decide := true}) [setup, move, runDecoded, execInstWithSvc,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    Reg.x0, Reg.x1, Reg.x19, Reg.x20, Reg.x28, Reg.xzr, State.advancePC, evalLogical, shiftVal, shift64, BitVec.add_assoc]

def accepted (tag : BitVec 8) : Prop := tag = 2#8 ∨ tag = 3#8

instance (tag : BitVec 8) : Decidable (accepted tag) := by unfold accepted; infer_instance

private theorem test_flags (tag : BitVec 8) :
    let flags := (AddWithCarry32 (AddWithCarry32 (tag.setWidth 32) 4294967293#32 true).1 4294967294#32 true).2
    (flags.c = true ∧ flags.z = false) ↔ ¬ accepted tag := by
  have check : ∀ b : BitVec 8,
      let flags := (AddWithCarry32 (AddWithCarry32 (b.setWidth 32) 4294967293#32 true).1 4294967294#32 true).2
      (flags.c = true ∧ flags.z = false) ↔ ¬ accepted b := by decide +kernel
  exact check tag

structure TagDecision (s t : State) : Prop where
  pc : t.pc = s.pc + (if accepted (s.mem.read8 (s.readReg64 .x20)) then 16#64 else 396#64)
  tag : t.readReg64 .x21 = (s.mem.read8 (s.readReg64 .x20)).setWidth 64
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  modulus : t.readReg64 .x28 = s.readReg64 .x28
  statusCode : t.readReg64 .x0 = s.readReg64 .x0
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  running : t.status = s.status

theorem tag_decision (s : State) (access : s.mem.canRead (s.regs.regs 20#5) 1 = true) :
    TagDecision s (runDecoded testTag s) := by
  by_cases ok : accepted (s.mem.read8 (s.regs.regs 20#5)) <;>
    constructor <;> simp (config := {decide := true}) [testTag, runDecoded, execInstWithSvc, execLdr,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    Reg.x0, Reg.x21, Reg.x9, Reg.x19, Reg.x20, Reg.x28, Reg.xzr, State.advancePC, State.setPC, State.setPState,
    State.readReg32, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    execAddSubImm, evalAddSub, ConditionHolds, access, test_flags, ok, BitVec.add_assoc]


end Crypto.Secp256k1.LiftX.ARM64
