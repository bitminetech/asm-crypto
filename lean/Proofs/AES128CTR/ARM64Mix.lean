import Proofs.AES128CTR.ARM64Code
import Proofs.AES128CTR.Mix
import Proofs.Poly1305.ARM64Replay
import Proofs.ChaCha20.KernelBV

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

private def reg (i : Nat) : Arm64.Reg := .gpr (BitVec.ofNat 5 i)

private def binary (op : Arm64.LogicalOp) (dst a b : Nat) : Arm64.Instr :=
  .logicalShift .W64 op (reg dst) (reg a) (reg b) .LSL 0

private def mergeRow (mask : Nat) (direction : Arm64.ShiftType) (amount : Nat) : List Arm64.Instr :=
  [.logicalShift .W64 .AND .x13 (reg mask) .x11 direction amount, binary .ORR 12 12 13]

def shiftRowsCode : List Arm64.Instr :=
  [.logicalImm .W64 .AND .x12 .x11 0x1111111111111111#64] ++
    mergeRow 3 .LSR 4 ++ mergeRow 4 .LSL 12 ++ mergeRow 5 .LSR 8 ++ mergeRow 6 .LSL 8 ++
    mergeRow 7 .LSR 12 ++ mergeRow 8 .LSL 4

def middleColumnsCode : List Arm64.Instr :=
  [.bitfield .W64 .UBFM .x13 .x12 1 63,
   .logicalImm .W64 .AND .x13 .x13 0x7777777777777777#64,
   .bitfield .W64 .UBFM .x14 .x12 61 60,
   .logicalImm .W64 .AND .x14 .x14 0x8888888888888888#64,
   binary .ORR 13 13 14, binary .EOR 12 12 13,
   .bitfield .W64 .UBFM .x14 .x12 2 63,
   .logicalImm .W64 .AND .x14 .x14 0x3333333333333333#64,
   .bitfield .W64 .UBFM .x15 .x12 62 61,
   .logicalImm .W64 .AND .x15 .x15 0xCCCCCCCCCCCCCCCC#64,
   binary .ORR 14 14 15, binary .EOR 13 13 14]

theorem mix_fragments_bound :
    checkStraightLine (routineImage mixInstructions) 0x1c shiftRowsCode = true ∧
    checkStraightLine (routineImage mixInstructions) 0x54 middleColumnsCode = true := by
  decide +kernel

structure RowMasks (s : Arm64.State) : Prop where
  right4 : s.readReg64 .x3 = 0x0222022202220222#64
  left12 : s.readReg64 .x4 = 0x2000200020002000#64
  right8 : s.readReg64 .x5 = 0x0044004400440044#64
  left8 : s.readReg64 .x6 = 0x4400440044004400#64
  right12 : s.readReg64 .x7 = 0x0008000800080008#64
  left4 : s.readReg64 .x8 = 0x8880888088808880#64

def loadRowMasksCode : List Arm64.Instr :=
  [.adr false .x9 0x224#64, .ldp .W64 false .x3 .x4 (.Offset .x9 0),
   .ldp .W64 false .x5 .x6 (.Offset .x9 16), .ldp .W64 false .x7 .x8 (.Offset .x9 32)]

def rowMaskAddress (s : Arm64.State) : BitVec 64 := s.pc + 0x224#64

def rowMaskWords : Vector (BitVec 64) 6 :=
  #v[0x0222022202220222#64, 0x2000200020002000#64, 0x0044004400440044#64,
     0x4400440044004400#64, 0x0008000800080008#64, 0x8880888088808880#64]

set_option maxRecDepth 4096 in
theorem row_masks_bound :
    let pool : Crypto.HMACSHA256.Routine := ⟨literalsOffset, literals⟩
    ((mixInstructions.drop 1).take 4).mapM Crypto.Keccak256.ARM64.decodeChunk = some loadRowMasksCode ∧
      mixOffset + 0x228 = literalsOffset ∧
      ∀ i : Fin 6, pool.readLittle (8 * i.val) 8 = some (rowMaskWords.get i).toNat := by
  decide +kernel

structure RowMaskAccess (s : Arm64.State) : Prop where
  readable : ∀ i : Fin 6, s.mem.canRead (rowMaskAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  values : ∀ i : Fin 6, s.mem.read64 (rowMaskAddress s + BitVec.ofNat 64 (8 * i.val)) = rowMaskWords.get i

set_option maxRecDepth 4096 in
theorem load_row_masks_effect (s : Arm64.State) (access : RowMaskAccess s) :
    let out := runDecoded loadRowMasksCode s
    RowMasks out ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 16#64 ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
      out.readReg64 .x2 = s.readReg64 .x2 ∧ out.readReg64 .lr = s.readReg64 .lr := by
  have d0 := access.readable 0; have d1 := access.readable 1; have d2 := access.readable 2
  have d3 := access.readable 3; have d4 := access.readable 4; have d5 := access.readable 5
  have v0 := access.values 0; have v1 := access.values 1; have v2 := access.values 2
  have v3 := access.values 3; have v4 := access.values 4; have v5 := access.values 5
  simp [rowMaskAddress, rowMaskWords, Vector.get, BitVec.add_assoc] at d0 d1 d2 d3 d4 d5 v0 v1 v2 v3 v4 v5
  simp (config := {decide := true}) [loadRowMasksCode, runDecoded, Arm64.execInstWithSvc, Arm64.execLdp,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
    Arm64.Reg.x9, Arm64.Reg.lr, d0, d1, d2, d3, d4, d5, BitVec.add_assoc]
  exact ⟨v0, v1, v2, v3, v4, v5⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem shift_rows_effect (s : Arm64.State) (masks : RowMasks s) :
    let out := runDecoded shiftRowsCode s
    out.readReg64 .x12 = shiftRowsPlane (s.readReg64 .x11) ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 52#64 := by
  obtain ⟨right4, left12, right8, left8, right12, left4⟩ := masks
  simp (config := {decide := true}) [shiftRowsCode, mergeRow, binary, reg, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, BitVec.add_assoc]
  change s.readReg64 .x3 = _ at right4
  change s.readReg64 .x4 = _ at left12
  change s.readReg64 .x5 = _ at right8
  change s.readReg64 .x6 = _ at left8
  change s.readReg64 .x7 = _ at right12
  change s.readReg64 .x8 = _ at left4
  rw [right4, left12, right8, left8, right12, left4]
  generalize s.readReg64 (Arm64.Reg.gpr 11#5) = word
  unfold shiftRowsPlane
  bv_kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem middle_columns_effect (s : Arm64.State) :
    let out := runDecoded middleColumnsCode s
    let input := s.readReg64 .x12
    let rotation := rotateOne input
    let sum := input ^^^ rotation
    out.readReg64 .x12 = sum ∧ out.readReg64 .x13 = rotation ^^^ rotateTwo sum ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 48#64 := by
  simp (config := {decide := true}) [middleColumnsCode, binary, reg, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.execBitfield, Arm64.evalBitfield, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15,
    BitVec.add_assoc, rotateOne, rotateTwo]

end Crypto.AES128CTR.ARM64
