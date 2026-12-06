import Proofs.AES128GCMAD.ARMCalls
import Proofs.AES128GCMAE.ARMArguments

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.AES128GCMAE.ARM64 (addOffset addRegisters move zeroBlocks nonceBlocks dataCounter prepareEncryption
  setAssociated hashCiphertext hashLengths writeResult associatedHeader associatedAddr associated_arguments)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage run_append)

def scheduleArgs : List Instr := [move .x0 .x19, addOffset .x1 .sp 0#12]

def recordCiphertext : List Instr :=
  [.ldr .W64 .X64 false .x25 (.Offset .x21 8), addRegisters .x25 .x21 .x25]

def combineTag : List Instr := writeResult.take 6

def decipherArgs : List Instr :=
  [addOffset .x0 .sp 0#12, addOffset .x1 .sp 800#12, move .x2 .x25, addOffset .x3 .x23 24#12,
    move .x4 .x24, .moveWide .W64 .MOVZ .x5 1#16 0]

def outputHeaderWrite : List Instr :=
  [.moveWide .W64 .MOVZ .x9 24#16 0, .str .X64 .x9 (.Offset .x23 8),
    .str .X64 .x24 (.Offset .x23 16), .moveWide .W64 .MOVZ .x0 0#16 0]

set_option maxRecDepth 10000 in
theorem fragment_layout :
    checkStraightLine (routineImage instructions) 0x5c scheduleArgs = true ∧
    checkStraightLine (routineImage instructions) 0x68 zeroBlocks = true ∧
    checkStraightLine (routineImage instructions) 0x78 nonceBlocks = true ∧
    checkStraightLine (routineImage instructions) 0x90 dataCounter = true ∧
    checkStraightLine (routineImage instructions) 0xa4 prepareEncryption = true ∧
    checkStraightLine (routineImage instructions) 0xb8 (recordCiphertext ++ setAssociated) = true ∧
    checkStraightLine (routineImage instructions) 0xe0 hashCiphertext = true ∧
    checkStraightLine (routineImage instructions) 0xf4 hashLengths = true ∧
    checkStraightLine (routineImage instructions) 0x128 combineTag = true ∧
    checkStraightLine (routineImage instructions) 0x15c decipherArgs = true ∧
    checkStraightLine (routineImage instructions) 0x178 outputHeaderWrite = true := by
  decide +kernel

def ciphertextAddress (s : State) : BitVec 64 := s.readReg64 .x21 + s.mem.read64 (s.readReg64 .x21 + 8#64)

set_option maxRecDepth 7000 in
theorem record_ciphertext_effect (s : State) (readable : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    let out := runDecoded recordCiphertext s
    out.readReg64 .x25 = ciphertextAddress s ∧ out.mem = s.mem ∧ out.sp = s.sp ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧ out.readReg64 .x24 = s.readReg64 .x24 ∧
      out.status = s.status ∧ out.pc = s.pc + 8#64 := by
  simp only [Reg.x21] at readable
  simp (config := {decide := true}) [recordCiphertext, ciphertextAddress, runDecoded, addRegisters,
    execInstWithSvc, execLdr, evalAddSub, addWithCarry64_add, shiftVal, shift64, State.readReg, State.writeReg,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
    Reg.x21, Reg.x22, Reg.x24, Reg.x25, readable, BitVec.add_assoc]

set_option maxRecDepth 7000 in
theorem first_hash_arguments (s : State) (sealedOffset : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true)
    (aadOffset : s.mem.canRead (associatedHeader s) 8 = true)
    (aadLength : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true) :
    let out := runDecoded (recordCiphertext ++ setAssociated) s
    out.readReg64 .x0 = s.sp + 768#64 ∧ out.readReg64 .x1 = s.sp + 704#64 ∧
      out.readReg64 .x2 = associatedAddr s ∧ out.readReg64 .x3 = s.mem.read64 (s.readReg64 .x22 + 16#64) ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 36#64 := by
  let source := runDecoded recordCiphertext s
  obtain ⟨_, memory, stack, aad, _, live, pc⟩ := record_ciphertext_effect s sealedOffset
  change source.mem = s.mem at memory
  change source.sp = s.sp at stack
  change source.readReg64 .x22 = s.readReg64 .x22 at aad
  change source.pc = s.pc + 8#64 at pc
  have offset : source.mem.canRead (associatedHeader source) 8 = true := by
    simpa only [associatedHeader, memory, aad] using aadOffset
  have length : source.mem.canRead (source.readReg64 .x22 + 16#64) 8 = true := by
    simpa only [memory, aad] using aadLength
  obtain ⟨y, h, input, count, outSP, outMem, outLive, outPC⟩ := associated_arguments source offset length
  simp only [run_append]
  refine ⟨?_, ?_, ?_, ?_, outMem.trans memory, outSP.trans stack, outLive.trans live, ?_⟩
  · simpa only [stack] using y
  · simpa only [stack] using h
  · simpa only [associatedAddr, associatedHeader, memory, aad] using input
  · simpa only [memory, aad] using count
  · simpa only [pc, BitVec.add_assoc, BitVec.reduceAdd] using outPC

theorem decipher_args_effect (s : State) :
    let out := runDecoded decipherArgs s
    out.readReg64 .x0 = s.sp ∧ out.readReg64 .x1 = s.sp + 800#64 ∧
      out.readReg64 .x2 = s.readReg64 .x25 ∧ out.readReg64 .x3 = s.readReg64 .x23 + 24#64 ∧
      out.readReg64 .x4 = s.readReg64 .x24 ∧ out.readReg64 .x5 = 1#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 24#64 := by
  simp (config := {decide := true}) [decipherArgs, runDecoded, addOffset, move, execInstWithSvc, execMoveWide,
    evalAddSub, evalLogical, addWithCarry64_add, shiftVal, shift64, State.readReg, State.writeReg,
    Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x23, Reg.x24, Reg.x25, BitVec.add_assoc]

end Crypto.AES128GCMAD.ARM64
