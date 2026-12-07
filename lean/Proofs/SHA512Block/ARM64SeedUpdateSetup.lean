import Proofs.SHA512Block.ARM64SeedCopyStep

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

def updateFrontCode : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
    .ldr .W64 .X64 false .x9 (.Offset .x1 8#64),
    .ldr .W64 .X64 false .x21 (.Offset .x1 16#64),
    .addSubShift .W64 .ADD .x20 .x1 .x9 .LSL 0,
    .ldr .W64 .X64 false .x9 (.Offset .x19 64#64),
    .logicalImm .W64 .AND .x22 .x9 127#64,
    .addSubShift .W64 .ADD .x9 .x9 .x21 .LSL 0,
    .str .X64 .x9 (.Offset .x19 64#64), .cbz .W64 false .x22 80#64]

def updateFrontCodeAt (delta : Word) := updateFrontCode.take 8 ++ [.cbz .W64 false .x22 delta]

def updateShortCode : List Arm64.Instr :=
  [.bitfield .W64 .UBFM .x2 .x21 7 63, .cbz .W64 false .x2 20#64]

def updateShortCodeAt (delta : Word) := updateShortCode.take 1 ++ [.cbz .W64 false .x2 delta]

def updateTailArgsCode : List Arm64.Instr :=
  [.logicalImm .W64 .AND .x10 .x21 127#64, .addSubImm .W64 .ADD .x11 .x19 72#12 false]

theorem updateSetup_decodes : checkStraightLine SeedRoutine.update.image 28 updateFrontCode = true ∧
    checkStraightLine SeedRoutine.update.image 140 updateShortCode = true ∧
    checkStraightLine SeedRoutine.update.image 164 updateTailArgsCode = true := by decide +kernel

structure UpdateFrontGrants (s : Arm64.State) : Prop where
  offsetRead : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true
  lengthRead : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true
  countRead : s.mem.canRead (s.readReg64 .x0 + 64#64) 8 = true
  countWrite : s.mem.canWrite (s.readReg64 .x0 + 64#64) 8 = true
  length : s.mem.read64 (s.readReg64 .x1 + 16#64) = 32#64
  count : s.mem.read64 (s.readReg64 .x0 + 64#64) = 0#64

structure UpdateFrontView (s out : Arm64.State) (advance : Word := 112#64) : Prop where
  memory : out.mem = s.mem.write64 (s.readReg64 .x0 + 64#64) 32#64
  source : out.readReg64 .x20 = s.readReg64 .x1 + s.mem.read64 (s.readReg64 .x1 + 8#64)
  count : out.readReg64 .x21 = 32#64
  context : out.readReg64 .x19 = s.readReg64 .x0
  stack : out.sp = s.sp
  pc : out.pc = s.pc + advance
  status : out.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem updateFront_effect_at (s : Arm64.State) (ready : UpdateFrontGrants s) (delta : Word) :
    UpdateFrontView s (runDecoded (updateFrontCodeAt delta) s) (32#64 + delta) := by
  obtain ⟨off, len, count, write, length, empty⟩ := ready
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte]
    at off len count write length empty
  have mask : Arm64.evalLogical .W64 .AND 0#64 127#64 Arm64.PState.zero = (0#64, none) := rfl
  constructor <;>
    simp (config := {decide := true}) [updateFrontCodeAt, updateFrontCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.execLogicalImm, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, addWithCarry64_add,
      off, len, count, write, length, empty, mask, BitVec.add_assoc]

theorem updateFront_effect (s : Arm64.State) (ready : UpdateFrontGrants s) :
    UpdateFrontView s (runDecoded updateFrontCode s) :=
  updateFront_effect_at s ready 80#64

structure UpdateTailView (s out : Arm64.State) (advance : Word := 32#64) : Prop where
  memory : out.mem = s.mem
  source : out.readReg64 .x20 = s.readReg64 .x20
  target : out.readReg64 .x11 = s.readReg64 .x19 + 72#64
  count : out.readReg64 .x10 = 32#64
  context : out.readReg64 .x19 = s.readReg64 .x19
  stack : out.sp = s.sp
  pc : out.pc = s.pc + advance
  status : out.status = s.status

set_option maxHeartbeats 2000000 in
theorem updateTail_effect_at (s : Arm64.State) (ready : s.readReg64 .x21 = 32#64) (delta : Word) :
    UpdateTailView s (runDecoded updateTailArgsCode (runDecoded (updateShortCodeAt delta) s)) (12#64 + delta) := by
  have length : s.regs.regs 21#5 = 32#64 := ready
  have short : Arm64.evalBitfield .W64 .UBFM 0#64 32#64 7 63 = 0#64 := by decide +kernel
  have mask : Arm64.evalLogical .W64 .AND 32#64 127#64 Arm64.PState.zero = (32#64, none) := rfl
  constructor <;>
    simp (config := {decide := true}) [updateShortCodeAt, updateShortCode, updateTailArgsCode, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, length, short, mask, BitVec.add_assoc]
  bv_omega

theorem updateTail_effect (s : Arm64.State) (ready : s.readReg64 .x21 = 32#64) :
    UpdateTailView s (runDecoded updateTailArgsCode (runDecoded updateShortCode s)) :=
  updateTail_effect_at s ready 20#64

end Crypto.SHA512Block.ARM64
