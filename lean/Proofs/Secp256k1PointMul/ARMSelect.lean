import Proofs.Secp256k1PointMul.ARMControl
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

def wordOffset (i : Nat) : BitVec 64 := BitVec.ofNat 64 (8 * i)

def maskCode : List Instr :=
  [.logicalImm .W64 .AND .x10 .x10 1,
   .addSubImm .W64 .SUB .x10 .x10 1 false,
   .moveWide .W64 .MOVZ .x9 0 0,
   .addSubImm .W64 .ADD .x11 .sp 96 false]

def selectCode : List Instr :=
  [.ldr .W64 .X64 false .x12 (.RegOffset .sp .x9 .UXTX 0),
   .ldr .W64 .X64 false .x13 (.RegOffset .x11 .x9 .UXTX 0),
   .logicalShift .W64 .EOR .x13 .x13 .x12 .LSL 0,
   .logicalShift .W64 .AND .x13 .x13 .x10 .LSL 0,
   .logicalShift .W64 .EOR .x12 .x12 .x13 .LSL 0,
   .str .X64 .x12 (.RegOffset .sp .x9 .UXTX 0),
   .addSubImm .W64 .ADD .x9 .x9 8 false,
   .addSubImm .W64 .SUBS .xzr .x9 96 false,
   .bCond .CC (-32#64)]

theorem select_slices :
    ((PointMulImage.ARM64.instructions.drop 50).take 4).mapM Crypto.Keccak256.ARM64.decodeChunk = some maskCode ∧
    ((PointMulImage.ARM64.instructions.drop 54).take 9).mapM Crypto.Keccak256.ARM64.decodeChunk = some selectCode :=
  by decide +kernel

structure MaskView (s out : State) : Prop where
  mask : out.readReg64 .x10 = if !(s.readReg64 .x10).getLsbD 0 then -1#64 else 0#64
  cursor : out.readReg64 .x9 = 0#64
  alternate : out.readReg64 .x11 = s.sp + 96#64
  index : out.readReg64 .x21 = s.readReg64 .x21
  scalar : out.readReg64 .x20 = s.readReg64 .x20
  output : out.readReg64 .x19 = s.readReg64 .x19
  pool : out.readReg64 .x28 = s.readReg64 .x28
  stack : out.sp = s.sp
  status : out.status = s.status
  mem : out.mem = s.mem
  pc : out.pc = s.pc + 16#64

private theorem mask_bit (x : BitVec 64) :
    (x &&& 1#64) - 1#64 = if !x.getLsbD 0 then -1#64 else 0#64 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide +kernel

set_option maxRecDepth 8192 in
theorem mask_effect (s : State) : MaskView s (runDecoded maskCode s) := by
  constructor <;> simp (config := {decide := true}) [maskCode, runDecoded,
    execInstWithSvc, execLogicalImm, evalLogical, execAddSubShift, execAddSubImm,
    execMoveWide, evalAddSub, shiftVal, shift64, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    BitVec.add_assoc, addWithCarry64_add, Crypto.ARM64.Imported.addWithCarry64_sub]
  simpa using (Crypto.ARM64.Imported.addWithCarry64_sub (s.regs.regs 10#5 &&& 1#64) 1#64).trans
    (mask_bit (s.regs.regs 10#5))

def selectAddress (s : State) := s.sp + s.readReg64 .x9

def selectOther (s : State) := s.readReg64 .x11 + s.readReg64 .x9

structure SelectGrant (s : State) : Prop where
  aligned : s.spAligned = true
  left : s.mem.canRead (selectAddress s) 8 = true
  right : s.mem.canRead (selectOther s) 8 = true
  write : s.mem.canWrite (selectAddress s) 8 = true

structure SelectView (s out : State) (bit : Bool) (i : Fin 12) : Prop where
  mem : out.mem = s.mem.write64 (selectAddress s) (s.mem.read64 (if bit then selectOther s else selectAddress s))
  cursor : out.readReg64 .x9 = wordOffset (i.val + 1)
  mask : out.readReg64 .x10 = s.readReg64 .x10
  alternate : out.readReg64 .x11 = s.readReg64 .x11
  scalar : out.readReg64 .x20 = s.readReg64 .x20
  index : out.readReg64 .x21 = s.readReg64 .x21
  output : out.readReg64 .x19 = s.readReg64 .x19
  pool : out.readReg64 .x28 = s.readReg64 .x28
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + (if i.val + 1 < 12 then 0#64 else 36#64)

private theorem indexBump (i : Fin 12) : wordOffset i.val + 8#64 = wordOffset (i.val + 1) := by
  unfold wordOffset
  rw [Nat.mul_succ, BitVec.ofNat_add]

private theorem selectFlag (i : Fin 12) :
    ConditionHolds .CC (AddWithCarry64 (wordOffset (i.val + 1)) 18446744073709551519#64 true).2 =
      decide (i.val + 1 < 12) := by revert i; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem select_effect (s : State) (i : Fin 12) (bit : Bool) (ready : SelectGrant s)
    (cursor : s.readReg64 .x9 = wordOffset i.val)
    (mask : s.readReg64 .x10 = if bit then -1#64 else 0#64) :
    SelectView s (runDecoded selectCode s) bit i := by
  obtain ⟨aligned, left, right, write⟩ := ready
  unfold State.spAligned at aligned
  have idx : s.regs.regs 9#5 = wordOffset i.val := cursor
  have maskBits : s.regs.regs 10#5 = if bit then -1#64 else 0#64 := mask
  simp (config := {decide := true}) [selectAddress, selectOther, State.readReg64, RegFile.read,
    idx] at left right write
  by_cases more : i.val + 1 < 12 <;> constructor <;>
    simp (config := {decide := true}) [selectCode, selectAddress, selectOther, runDecoded,
      execInstWithSvc, execLdr, execStr, execLogicalShift, execAddSubImm,
      evalAddSub, evalLogical, shiftVal, shift64, evalAddrMode,
      extendVal, State.spAligned, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, State.setMem, State.setPState,
      RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized,
      addWithCarry64_add, aligned, left, right, write, idx, maskBits, indexBump, selectFlag,
      more, BitVec.add_assoc]
  all_goals
    let l := s.sp + wordOffset i.val
    let r := s.readReg64 .x11 + wordOffset i.val
    have result := select_word bit (s.mem.read64 l) (s.mem.read64 r)
    cases bit <;> simpa [l, r, State.readReg64, RegFile.read] using congrArg (s.mem.write64 l) result

end Crypto.Secp256k1.PointMul.ARM64
