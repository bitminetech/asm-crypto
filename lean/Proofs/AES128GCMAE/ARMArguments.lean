import Proofs.AES128GCMAE.ARMFragments

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

def sourceHeader (s : State) : BitVec 64 := s.readReg64 .x21 + 8#64
def associatedHeader (s : State) : BitVec 64 := s.readReg64 .x22 + 8#64

def ciphertextAddr (s : State) : BitVec 64 := s.readReg64 .x23 + 24#64
def associatedAddr (s : State) : BitVec 64 := s.readReg64 .x22 + s.mem.read64 (associatedHeader s)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3500000 in
theorem ciphertext_arguments (s : State) (source : s.mem.canRead (sourceHeader s) 8 = true) :
    let out := runDecoded setCiphertext s
    out.readReg64 .x0 = s.sp ∧ out.readReg64 .x1 = s.sp + 800#64 ∧
      out.readReg64 .x2 = s.readReg64 .x21 + s.mem.read64 (sourceHeader s) ∧
      out.readReg64 .x3 = ciphertextAddr s ∧ out.readReg64 .x4 = s.readReg64 .x24 ∧ out.readReg64 .x5 = 1#64 ∧
      out.readReg64 .x25 = ciphertextAddr s ∧ out.sp = s.sp ∧ out.mem = s.mem ∧
      out.status = s.status ∧ out.pc = s.pc + 32#64 := by
  simp only [sourceHeader, Reg.x21] at source
  simp (config := {decide := true}) [setCiphertext, addOffset, addRegisters, move, sourceHeader, ciphertextAddr, runDecoded,
    execInstWithSvc, execAddSubImm, execAddSubShift, execLdr, execMoveWide, evalAddSub, evalLogical,
    addWithCarry64_add, State.readReg, State.writeReg, shiftVal, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
    Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x21, Reg.x23, Reg.x24, Reg.x25,
    source, BitVec.add_assoc]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3500000 in
theorem associated_arguments (s : State) (offset : s.mem.canRead (associatedHeader s) 8 = true)
    (length : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true) :
    let out := runDecoded setAssociated s
    out.readReg64 .x0 = s.sp + 768#64 ∧ out.readReg64 .x1 = s.sp + 704#64 ∧
      out.readReg64 .x2 = associatedAddr s ∧ out.readReg64 .x3 = s.mem.read64 (s.readReg64 .x22 + 16#64) ∧
      out.sp = s.sp ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.pc = s.pc + 28#64 := by
  simp only [associatedHeader, Reg.x22] at offset length
  simp (config := {decide := true}) [setAssociated, addOffset, addRegisters, move, associatedHeader, associatedAddr, runDecoded,
    execInstWithSvc, execAddSubImm, execAddSubShift, execLdr, evalAddSub, evalLogical,
    addWithCarry64_add, State.readReg, State.writeReg, shiftVal, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
    Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x9, Reg.x10, Reg.x22, offset, length, BitVec.add_assoc]

end Crypto.AES128GCMAE.ARM64
