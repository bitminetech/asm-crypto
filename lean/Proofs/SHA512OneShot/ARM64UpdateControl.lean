import Proofs.SHA512Block.ARM64SeedUpdateSetup

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (updateFrontCode updateFrontCodeAt updateShortCode updateShortCodeAt updateTailArgsCode SeedRoutine)

structure UpdateFrontGrants (s : Arm64.State) (bytes : Word) : Prop where
  offsetRead : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true
  lengthRead : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true
  countRead : s.mem.canRead (s.readReg64 .x0 + 64#64) 8 = true
  countWrite : s.mem.canWrite (s.readReg64 .x0 + 64#64) 8 = true
  length : s.mem.read64 (s.readReg64 .x1 + 16#64) = bytes
  count : s.mem.read64 (s.readReg64 .x0 + 64#64) = 0#64

structure UpdateFrontView (s out : Arm64.State) (bytes : Word) (advance : Word := 112#64) : Prop where
  memory : out.mem = s.mem.write64 (s.readReg64 .x0 + 64#64) bytes
  source : out.readReg64 .x20 = s.readReg64 .x1 + s.mem.read64 (s.readReg64 .x1 + 8#64)
  count : out.readReg64 .x21 = bytes
  context : out.readReg64 .x19 = s.readReg64 .x0
  stack : out.sp = s.sp
  pc : out.pc = s.pc + advance
  status : out.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem updateFront_effect_at (s : Arm64.State) (bytes : Word) (ready : UpdateFrontGrants s bytes) (delta : Word) :
    UpdateFrontView s (runDecoded (updateFrontCodeAt delta) s) bytes (32#64 + delta) := by
  obtain ⟨off, len, count, write, length, empty⟩ := ready
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte]
    at off len count write length empty
  constructor <;>
    simp (config := {decide := true}) [updateFrontCodeAt, updateFrontCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.execLogicalImm, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, addWithCarry64_add,
      off, len, count, write, length, empty, BitVec.add_assoc]

theorem updateFront_effect (s : Arm64.State) (bytes : Word) (ready : UpdateFrontGrants s bytes) :
    UpdateFrontView s (runDecoded updateFrontCode s) bytes :=
  updateFront_effect_at s bytes ready 80#64

structure BlockGate (s out : Arm64.State) (emptyAdvance : Word := 24#64) : Prop where
  count : out.readReg64 .x2 = s.readReg64 .x21 >>> 7
  length : out.readReg64 .x21 = s.readReg64 .x21
  source : out.readReg64 .x20 = s.readReg64 .x20
  context : out.readReg64 .x19 = s.readReg64 .x19
  stack : out.sp = s.sp
  memory : out.mem = s.mem
  cursor : out.pc = s.pc + (if s.readReg64 .x21 >>> 7 = 0#64 then emptyAdvance else 8#64)
  status : out.status = s.status

set_option maxHeartbeats 2000000 in
theorem updateBlockGate_effect_at (s : Arm64.State) (delta : Word) :
    BlockGate s (runDecoded (updateShortCodeAt delta) s) (4#64 + delta) := by
  by_cases empty : s.regs.regs 21#5 >>> 7 = 0#64 <;>
    constructor <;> simp (config := {decide := true}) [updateShortCodeAt, updateShortCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execBitfield, Arm64.evalBitfield, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, empty, BitVec.add_assoc]

theorem updateBlockGate_effect (s : Arm64.State) : BlockGate s (runDecoded updateShortCode s) :=
  updateBlockGate_effect_at s 20#64

def fullCall : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0,
    .logicalShift .W64 .ORR .x1 .xzr .x20 .LSL 0,
    .addSubShift .W64 .ADD .x20 .x20 .x2 .LSL 7,
    .bl 304#64]

set_option maxRecDepth 8192 in
theorem fullCall_decodes : [148, 152, 156, 160].mapM (decodeAt SeedRoutine.update.image) = some fullCall := by decide +kernel

structure FullCallView (s out : Arm64.State) : Prop where
  hash : out.readReg64 .x0 = s.readReg64 .x19
  source : out.readReg64 .x1 = s.readReg64 .x20
  count : out.readReg64 .x2 = s.readReg64 .x2
  nextSource : out.readReg64 .x20 = s.readReg64 .x20 + (s.readReg64 .x2 <<< 7)
  length : out.readReg64 .x21 = s.readReg64 .x21
  context : out.readReg64 .x19 = s.readReg64 .x19
  link : out.readReg64 .lr = s.pc + 16#64
  target : out.pc = s.pc + 316#64
  stack : out.sp = s.sp
  memory : out.mem = s.mem
  status : out.status = s.status

theorem fullCall_effect (s : Arm64.State) : FullCallView s (runDecoded fullCall s) := by
  constructor <;> simp (config := {decide := true}) [fullCall, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.execAddSubShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical,
    Arm64.evalAddSub, Arm64.checkRegSPAligned, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

structure TailArguments (s out : Arm64.State) : Prop where
  count : out.readReg64 .x10 = s.readReg64 .x21 &&& 127#64
  target : out.readReg64 .x11 = s.readReg64 .x19 + 72#64
  source : out.readReg64 .x20 = s.readReg64 .x20
  context : out.readReg64 .x19 = s.readReg64 .x19
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  cursor : out.pc = s.pc + 8#64
  status : out.status = s.status

theorem tailArguments_effect (s : Arm64.State) : TailArguments s (runDecoded updateTailArgsCode s) := by
  constructor <;> simp (config := {decide := true}) [updateTailArgsCode, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalImm, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

end Crypto.SHA512OneShot.ARM64
