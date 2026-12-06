import Proofs.KzgCellChallenge.ARMControl
import Proofs.KzgCellChallenge.ARMHeader

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

def loadCommitment : List Instr := [
  .ldr .W64 .X64 false .x9 (.Offset .x20 8),
  .ldr .W64 .X64 false .x9 (.RegOffset .x9 .x25 .UXTX 3)]

def loadProof : List Instr := [
  .ldr .W64 .X64 false .x9 (.Offset .x20 48),
  .moveWide .W64 .MOVZ .x10 48 0,
  .dataProc3 .W64 .MADD .x9 .x25 .x10 .x9]

theorem exact_address_blocks (image : Image) :
    decodeRange image 136 2 = some loadCommitment ∧ decodeRange image 248 3 = some loadProof := by
  cases image <;> decide +kernel

def tableAddress (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x20 + 8#64)
def tableEntry (s : State) : BitVec 64 := tableAddress s + (s.readReg64 .x25 <<< 3)

theorem load_commitment (s : State)
    (table : s.mem.canRead (s.readReg64 .x20 + 8#64) 8 = true)
    (entry : s.mem.canRead (tableEntry s) 8 = true) :
    let out := runDecoded loadCommitment s
    out.readReg64 .x9 = s.mem.read64 (tableEntry s) ∧ out.mem = s.mem ∧
      out.pc = s.pc + 8#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧
      ∀ r : Reg, r ≠ .x9 → out.readReg64 r = s.readReg64 r := by
  simp (config := {decide := true}) [tableEntry, tableAddress, State.readReg64, RegFile.read] at table entry
  simp (config := {decide := true}) [loadCommitment, tableEntry, tableAddress,
    runDecoded, execInstWithSvc, execLdr, evalAddrMode, extendVal,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
    State.writeReg, State.readReg, State.readReg64, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write, table, entry, BitVec.add_assoc]
  intro r left
  cases r <;> simp_all [State.readReg64, RegFile.read, RegFile.write]

theorem load_proof (s : State) (proofs : s.mem.canRead (s.readReg64 .x20 + 48#64) 8 = true) :
    let out := runDecoded loadProof s
    out.readReg64 .x9 = s.readReg64 .x25 * 48#64 + s.mem.read64 (s.readReg64 .x20 + 48#64) ∧
      out.mem = s.mem ∧ out.pc = s.pc + 12#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧
      ∀ r : Reg, r ≠ .x9 → r ≠ .x10 → out.readReg64 r = s.readReg64 r := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at proofs
  have proofsCommuted : s.mem.canRead (48#64 + s.regs.regs 20#5) 8 = true := by simpa only [BitVec.add_comm] using proofs
  simp (config := {decide := true}) [loadProof, runDecoded, execInstWithSvc, execLdr,
    execMoveWide, execDataProc3, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, Memory.readSized, State.writeReg, State.readReg, State.readReg64,
    State.writeReg64, State.advancePC, RegFile.read, RegFile.write, proofs, proofsCommuted, BitVec.add_assoc, BitVec.add_comm]
  constructor
  · bv_omega
  · intro r h9 h10
    cases r <;> simp_all [State.readReg64, State.readReg, RegFile.read, RegFile.write, Reg.x9, Reg.x10]

end Crypto.Kzg.CellChallenge.ARM64
