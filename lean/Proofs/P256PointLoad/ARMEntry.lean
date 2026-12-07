import Proofs.P256PointLoad.ARMCoordinates
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.ChaCha20.KernelBV

namespace Crypto.P256.PointLoad.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (callerEnter callerLeave)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd (Words)

set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

private def move (dest src : Reg) : Instr := .logicalShift .W64 .ORR dest .xzr src .LSL 0

def enter : List Instr := callerEnter 128

def setup : List Instr :=
  [move .x19 .x1, move .x20 .x0, .adr false .x28 0x1120#64, .moveWide .W64 .MOVZ .x0 5 0]

def testTag : List Instr :=
  [.ldr .W32 .B8 false .x9 (.Offset .x20 0), .addSubImm .W32 .SUBS .xzr .x9 4 false,
   .bCond .NE 0x19c#64]

def coordinateAddress (off : BitVec 12) : Instr := .addSubImm .W64 .ADD .x15 .x20 off false

def readModulus : List Instr :=
  [.ldp .W64 false .x13 .x14 (.Offset .x28 0), .ldp .W64 false .x15 .x16 (.Offset .x28 16)]

def xReject : Instr := .bCond .CS 0x164#64

def yReject : Instr := .bCond .CS 0x11c#64

def leave : List Instr := callerLeave 128

private def decodedSlice (i count : Nat) :=
  ((PointLoadImage.ARM64.instructions.drop i).take count).mapM Crypto.Keccak256.ARM64.decodeChunk

theorem entry_images :
    decodedSlice 0 8 = some enter ∧ decodedSlice 8 4 = some setup ∧
    decodedSlice 12 3 = some testTag ∧ decodedSlice 15 1 = some [coordinateAddress 1] ∧
    decodedSlice 22 2 = some readModulus ∧ decodedSlice 28 1 = some [xReject] ∧
    decodedSlice 32 1 = some [coordinateAddress 33] ∧ decodedSlice 39 2 = some readModulus ∧
    decodedSlice 46 1 = some [yReject] ∧ decodedSlice 117 8 = some leave := by decide +kernel

structure Setup (s t : State) : Prop where
  output : t.readReg64 .x19 = s.readReg64 .x1
  input : t.readReg64 .x20 = s.readReg64 .x0
  modulus : t.readReg64 .x28 = s.pc + 0x1128#64
  statusCode : t.readReg64 .x0 = 5#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 16#64
  running : t.status = s.status

theorem setup_effect (s : State) : Setup s (runDecoded setup s) := by
  constructor <;> simp (config := {decide := true}) [setup, move, runDecoded, execInstWithSvc,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    Reg.x0, Reg.x1, Reg.x19, Reg.x20, Reg.x28, Reg.xzr, State.advancePC, evalLogical, shiftVal, shift64, BitVec.add_assoc]

theorem tagZero (tag : BitVec 8) :
    (AddWithCarry32 (tag.setWidth 32) 4294967291#32 true).2.z = (tag == 4#8) := by
  let wide := tag.setWidth 32
  have value : (AddWithCarry32 wide 4294967291#32 true).1 = wide - 4#32 := by
    simp [AddWithCarry32, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_add,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 33), BitVec.sub_eq_add_neg, BitVec.add_assoc,
      BitVec.add_comm]
    rw [BitVec.add_comm wide 4294967291#32, ← BitVec.add_assoc,
      show 1#32 + 4294967291#32 = 4294967292#32 from rfl, BitVec.add_comm]
  change ((AddWithCarry32 wide 4294967291#32 true).1 == 0#32) = _
  rw [value]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro flag
    have exact32 : wide = 4#32 := by bv_omega
    have exact8 := congrArg (BitVec.setWidth 8) exact32
    simpa [wide, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)] using exact8
  · rintro rfl
    change 4#32 - 4#32 = 0#32
    decide +kernel

structure TagDecision (s t : State) : Prop where
  pc : t.pc = s.pc + (if s.mem.read8 (s.readReg64 .x20) = 4#8 then 12#64 else 420#64)
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  modulus : t.readReg64 .x28 = s.readReg64 .x28
  statusCode : t.readReg64 .x0 = s.readReg64 .x0
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  running : t.status = s.status

theorem tag_decision (s : State) (access : s.mem.canRead (s.regs.regs 20#5) 1 = true) :
    TagDecision s (runDecoded testTag s) := by
  constructor <;> simp (config := {decide := true}) [testTag, runDecoded, execInstWithSvc, execLdr,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    Reg.x0, Reg.x9, Reg.x19, Reg.x20, Reg.x28, Reg.xzr, State.advancePC, State.setPC, State.setPState,
    State.readReg32, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    execAddSubImm, evalAddSub, ConditionHolds, access, tagZero, BitVec.add_assoc]
  all_goals split <;> simp_all

def modulusGrants (s : State) : Prop :=
  s.mem.canRead (s.regs.regs 28#5) 8 = true ∧ s.mem.canRead (s.regs.regs 28#5 + 8#64) 8 = true ∧
    s.mem.canRead (s.regs.regs 28#5 + 16#64) 8 = true ∧ s.mem.canRead (s.regs.regs 28#5 + 24#64) 8 = true

def modulusWordsAt (s : State) : Words :=
  ⟨s.mem.read64 (s.readReg64 .x28), s.mem.read64 (s.readReg64 .x28 + 8#64),
    s.mem.read64 (s.readReg64 .x28 + 16#64), s.mem.read64 (s.readReg64 .x28 + 24#64)⟩

structure ModulusReads (s t : State) : Prop where
  values : modulusLimbs t = modulusWordsAt s
  coordinate : limbs t = limbs s
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 8#64
  pool : t.readReg64 .x28 = s.readReg64 .x28
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  code : t.readReg64 .x0 = s.readReg64 .x0
  running : t.status = s.status

theorem modulus_effect (s : State) (access : modulusGrants s) : ModulusReads s (runDecoded readModulus s) := by
  obtain ⟨a, b, c, d⟩ := access
  constructor <;> simp (config := {decide := true}) [readModulus, runDecoded, execInstWithSvc, execLdp,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15, Reg.x16, Reg.x28, Reg.x20, Reg.x19, Reg.x0, State.advancePC,
    limbs, modulusLimbs, modulusWordsAt, BitVec.add_assoc, a, b, c, d]

theorem reject_if_carry (s : State) (displacement : BitVec 64) :
    runDecoded [.bCond .CS displacement] s = s.setPC (s.pc + if s.pstate.c then displacement else 4#64) := by
  cases condition : s.pstate.c <;> simp [runDecoded, execInstWithSvc, ConditionHolds,
    condition, State.advancePC, State.setPC]

end Crypto.P256.PointLoad.ARM64
