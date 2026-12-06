import Proofs.KzgCellChallenge.ARMHeader

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

def cellStartCode : List Instr := [
  .ldr .W64 .X64 false .x9 (.Offset .x20 24),
  .ldr .W64 .X64 false .x10 (.RegOffset .x9 .x25 .UXTX 3),
  .dataProc1 .W64 .REV .x10 .x10,
  .ldr .W64 .X64 false .x9 (.Offset .x20 32),
  .ldr .W64 .X64 false .x11 (.RegOffset .x9 .x25 .UXTX 3),
  .dataProc1 .W64 .REV .x11 .x11,
  .stp .W64 .x10 .x11 (.PostIndex .x24 16),
  .ldr .W64 .X64 false .x9 (.Offset .x20 40),
  .addSubShift .W64 .ADD .x9 .x9 .x25 .LSL 11,
  .moveWide .W64 .MOVZ .x12 128 0]

theorem exact_cell_start (image : Image) : decodeRange image 192 10 = some cellStartCode := by
  cases image <;> decide +kernel

def recordHeader (s : State) (off : BitVec 64) : BitVec 64 := s.mem.read64 (s.readReg64 .x20 + off)
def indexAddress (s : State) (off : BitVec 64) : BitVec 64 := recordHeader s off + (s.readReg64 .x25 <<< 3)
def indexWord (s : State) (off : BitVec 64) : BitVec 64 := rev64 (s.mem.read64 (indexAddress s off))

def writeIndices (s : State) : Memory :=
  (s.mem.write64 (s.readReg64 .x24) (indexWord s 24#64)).write64
    (s.readReg64 .x24 + 8#64) (indexWord s 32#64)

structure CellStartGrants (s : State) : Prop where
  commitmentIndices : s.mem.canRead (s.readReg64 .x20 + 24#64) 8 = true
  commitmentIndex : s.mem.canRead (indexAddress s 24#64) 8 = true
  cellIndices : s.mem.canRead (s.readReg64 .x20 + 32#64) 8 = true
  cellIndex : s.mem.canRead (indexAddress s 32#64) 8 = true
  low : s.mem.canWrite (s.readReg64 .x24) 8 = true
  high : s.mem.canWrite (s.readReg64 .x24 + 8#64) 8 = true
  cellArray : (writeIndices s).canRead (s.readReg64 .x20 + 40#64) 8 = true

structure CellStartResult (s t : State) : Prop where
  source : t.readReg64 .x9 = (writeIndices s).read64 (s.readReg64 .x20 + 40#64) + (s.readReg64 .x25 <<< 11)
  destination : t.readReg64 .x24 = s.readReg64 .x24 + 16#64
  count : t.readReg64 .x12 = 128#64
  pc : t.pc = s.pc + 40#64
  status : t.status = s.status
  stack : t.sp = s.sp
  memory : t.mem = writeIndices s
  preserved : ∀ r : Reg, r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x24 →
    t.readReg64 r = s.readReg64 r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem writes_indices (s : State) (grants : CellStartGrants s) : CellStartResult s (runDecoded cellStartCode s) := by
  obtain ⟨ci, i, ct, t, low, high, cells⟩ := grants
  simp (config := {decide := true}) [indexAddress, recordHeader, indexWord, writeIndices,
    State.readReg64, RegFile.read] at ci i ct t low high cells
  constructor
  all_goals try (intro r h9 h10 h11 h12 h24)
  all_goals
    simp (config := {decide := true}) [cellStartCode, writeIndices, indexWord, indexAddress, recordHeader,
      runDecoded, execInstWithSvc, execLdr, execStp, execDataProc1, execMoveWide, execAddSubShift, evalAddSub,
      shiftVal, shift64, evalAddrMode, extendVal, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      MemWidth.bytes, Memory.readSized, Memory.writeSized, State.writeReg, State.readReg, State.readReg64,
      State.writeReg64, State.advancePC, State.setMem, RegFile.read, RegFile.write,
      ci, i, ct, t, low, high, cells, BitVec.add_assoc, addWithCarry64_add]

  cases r <;> simp_all [State.readReg64, State.readReg, RegFile.read, RegFile.write,
    Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x24]

end Crypto.Kzg.CellChallenge.ARM64
