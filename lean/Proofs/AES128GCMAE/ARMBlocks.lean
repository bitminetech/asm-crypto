import Proofs.AES128GCMAE.ARMFragments
import Proofs.ARM64.ImportedFetchMemory

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_writeSized)

def blockArea (s : State) : BitVec 64 := s.sp + 704#64
def counterArea (s : State) : BitVec 64 := s.sp + 800#64
def hashArea (s : State) : BitVec 64 := s.sp + 768#64

def emptyBlocks (s : State) : Memory :=
  let area := blockArea s
  let m := (s.mem.writeSized .X64 area 0#64).writeSized .X64 (area + 8#64) 0#64
  let m := (m.writeSized .X64 (area + 32#64) 0#64).writeSized .X64 (area + 40#64) 0#64
  (m.writeSized .X64 (area + 48#64) 0#64).writeSized .X64 (area + 56#64) 0#64

structure EmptyAccess (s : State) : Prop where
  first : s.mem.canWrite (blockArea s) 8 = true
  second : s.mem.canWrite (blockArea s + 8#64) 8 = true
  fifth : s.mem.canWrite (blockArea s + 32#64) 8 = true
  sixth : s.mem.canWrite (blockArea s + 40#64) 8 = true
  seventh : s.mem.canWrite (blockArea s + 48#64) 8 = true
  eighth : s.mem.canWrite (blockArea s + 56#64) 8 = true

set_option maxRecDepth 8500 in
set_option maxHeartbeats 4200000 in
theorem zero_blocks_effect (s : State) (grants : EmptyAccess s) :
    let out := runDecoded zeroBlocks s
    out.mem = emptyBlocks s ∧ out.readReg64 .x9 = blockArea s ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 16#64 := by
  obtain ⟨first, second, fifth, sixth, seventh, eighth⟩ := grants
  simp only [blockArea, BitVec.add_assoc, BitVec.reduceAdd] at first second fifth sixth seventh eighth
  simp (config := {decide := true}) [zeroBlocks, addOffset, zeroPair, emptyBlocks, blockArea, runDecoded,
    execInstWithSvc, execAddSubImm, execStp, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Reg.x9, Reg.x20, first, second, fifth, sixth, seventh, eighth, BitVec.add_assoc]

def ivHigh (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x20)
def ivLow (s : State) : BitVec 64 := (s.mem.read32 (s.readReg64 .x20 + 8#64)).zeroExtend 64

def nonceMemory (s : State) : Memory :=
  let blocks := s.readReg64 .x9
  let next := (s.mem.writeSized .X64 (blocks + 16#64) (ivHigh s)).writeSized .W32 (blocks + 24#64) (ivLow s)
  next.writeSized .W32 (blocks + 28#64) 0x01000000#64

structure NonceAccess (s : State) : Prop where
  high : s.mem.canRead (s.readReg64 .x20) 8 = true
  low : s.mem.canRead (s.readReg64 .x20 + 8#64) 4 = true
  first : s.mem.canWrite (s.readReg64 .x9 + 16#64) 8 = true
  second : s.mem.canWrite (s.readReg64 .x9 + 24#64) 4 = true
  last : s.mem.canWrite (s.readReg64 .x9 + 28#64) 4 = true

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4500000 in
theorem nonce_block_effect (s : State) (grants : NonceAccess s) :
    let out := runDecoded nonceBlocks s
    out.mem = nonceMemory s ∧ out.readReg64 .x10 = ivHigh s ∧ out.readReg64 .x11 = ivLow s ∧
      out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 24#64 := by
  obtain ⟨high, low, first, second, last⟩ := grants
  simp only [Reg.x20] at high low
  simp only [Reg.x9] at first second last
  simp (config := {decide := true}) [nonceBlocks, counterLiteral, nonceMemory, ivHigh, ivLow, runDecoded,
    execInstWithSvc, execLdr, execStr, execMoveWide, State.readReg, State.writeReg,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized,
    Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x20, high, low, first, second, last, BitVec.add_assoc]

def counterMemory (s : State) : Memory :=
  let target := counterArea s
  let next := (s.mem.writeSized .X64 target (s.readReg64 .x10)).writeSized .W32 (target + 8#64) (s.readReg64 .x11)
  next.writeSized .W32 (target + 12#64) 0x02000000#64

set_option maxRecDepth 8500 in
set_option maxHeartbeats 3600000 in
theorem counter_effect (s : State) (first : s.mem.canWrite (counterArea s) 8 = true)
    (second : s.mem.canWrite (counterArea s + 8#64) 4 = true)
    (last : s.mem.canWrite (counterArea s + 12#64) 4 = true) :
    let out := runDecoded dataCounter s
    out.mem = counterMemory s ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 20#64 := by
  simp only [counterArea, BitVec.add_assoc, BitVec.reduceAdd] at first second last
  simp (config := {decide := true}) [dataCounter, addOffset, counterLiteral, counterMemory, counterArea, runDecoded,
    execInstWithSvc, execAddSubImm, execStr, execMoveWide, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Reg.x9, Reg.x10, Reg.x11, Reg.x12, first, second, last, BitVec.add_assoc]

end Crypto.AES128GCMAE.ARM64
