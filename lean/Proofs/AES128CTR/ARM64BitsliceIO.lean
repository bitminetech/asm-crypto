import Proofs.AES128CTR.ARM64BitSequence
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

def bitsliceInputCode : List Arm64.Instr :=
  [.adr false .x10 0xbc8#64, .ldp .W64 false .x11 .x12 (.Offset .x10 0),
   .ldr .W64 .X64 false .x13 (.Offset .x10 16),
   .ldp .W64 false .x2 .x3 (.Offset .x0 0), .ldp .W64 false .x4 .x5 (.Offset .x0 16),
   .ldp .W64 false .x6 .x7 (.Offset .x0 32), .ldp .W64 false .x8 .x9 (.Offset .x0 48),
   .ldr .W64 .X64 false .x1 (.Offset .x1 0)]

def bitsliceOutputCode : List Arm64.Instr :=
  [.stp .W64 .x2 .x3 (.Offset .x0 0), .stp .W64 .x4 .x5 (.Offset .x0 16),
   .stp .W64 .x6 .x7 (.Offset .x0 32), .stp .W64 .x8 .x9 (.Offset .x0 48),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

set_option maxRecDepth 4096 in
theorem bitslice_io_bound :
    checkStraightLine (routineImage bitsliceInstructions) 0 bitsliceInputCode = true ∧
    checkStraightLine (routineImage bitsliceInstructions) 0x328 bitsliceOutputCode = true := by
  decide +kernel

theorem bitslice_mask_literals :
    let pool : Crypto.HMACSHA256.Routine := ⟨literalsOffset, literals⟩
    bitsliceOffset + 0xbc8 = literalsOffset + 48 ∧
      pool.readLittle 48 8 = some 0x00AA00AA00AA00AA ∧
      pool.readLittle 56 8 = some 0x0000CCCC0000CCCC ∧
      pool.readLittle 64 8 = some 0x00000000F0F0F0F0 := by
  decide +kernel

def bitsliceBuffer (s : Arm64.State) : BitVec 64 := s.readReg64 .x0

def bitslicePool (s : Arm64.State) : BitVec 64 := s.pc + 0xbc8#64

structure BitsliceReads (s : Arm64.State) : Prop where
  data : ∀ i : Fin 8, s.mem.canRead (bitsliceBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  literal : ∀ i : Fin 3, s.mem.canRead (bitslicePool s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  direction : s.mem.canRead (s.readReg64 .x1) 8 = true
  mask7 : s.mem.read64 (bitslicePool s) = 0x00AA00AA00AA00AA#64
  mask14 : s.mem.read64 (bitslicePool s + 8#64) = 0x0000CCCC0000CCCC#64
  mask28 : s.mem.read64 (bitslicePool s + 16#64) = 0x00000000F0F0F0F0#64

structure FixedBitsliceReads (s : Arm64.State) (mode : BitVec 64) : Prop extends BitsliceReads s where
  value : s.mem.read64 (s.readReg64 .x1) = mode

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem bitslice_load_effect (s : Arm64.State) (reads : BitsliceReads s) :
    let out := runDecoded bitsliceInputCode s
    wordState out = (fun i => s.mem.read64 (bitsliceBuffer s + BitVec.ofNat 64 (8 * i.val))) ∧
      TransposeMasks out ∧ bitsliceBuffer out = bitsliceBuffer s ∧ out.readReg64 .x1 = s.mem.read64 (s.readReg64 .x1) ∧
      out.readReg64 .lr = s.readReg64 .lr ∧ out.mem = s.mem ∧ out.status = s.status ∧
      out.sp = s.sp ∧ out.pc = s.pc + 32#64 := by
  have d0 := reads.data 0; have d1 := reads.data 1; have d2 := reads.data 2; have d3 := reads.data 3
  have d4 := reads.data 4; have d5 := reads.data 5; have d6 := reads.data 6; have d7 := reads.data 7
  have l0 := reads.literal 0; have l1 := reads.literal 1; have l2 := reads.literal 2
  have direction := reads.direction
  have m0 := reads.mask7; have m1 := reads.mask14; have m2 := reads.mask28
  simp (config := {decide := true}) [bitsliceBuffer, bitslicePool, Arm64.Reg.x0, BitVec.add_assoc]
    at d0 d1 d2 d3 d4 d5 d6 d7 l0 l1 l2 m0 m1 m2
  constructor
  · funext i
    fin_cases i <;>
      simp (config := {decide := true}) [bitsliceInputCode, runDecoded, wordState, wordRegister, bitsliceBuffer,
        Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
        Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg,
        Arm64.Reg.x0, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
        Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
        d0, d1, d2, d3, d4, d5, d6, d7, l0, l1, l2, Arm64.Reg.x1, direction, BitVec.add_assoc]
  · simp (config := {decide := true}) [bitsliceInputCode, runDecoded, bitsliceBuffer,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
      Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.lr, d0, d1, d2, d3, d4, d5, d6, d7, l0, l1, l2, Arm64.Reg.x1, direction, BitVec.add_assoc]
    exact ⟨m0, m1, m2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem bitslice_store_effect (s : Arm64.State)
    (writes : ∀ i : Fin 8, s.mem.canWrite (bitsliceBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded bitsliceOutputCode s
    out.mem = writeWords s.mem (bitsliceBuffer s) (fun i => wordState s (Fin.ofNat 8 i)) 8 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status := by
  let stores := bitsliceOutputCode.take 4
  let cleared : Arm64.Instr := .moveWide .W64 .MOVZ .x0 0 0
  have shape : bitsliceOutputCode = stores ++ [cleared, .ret .lr] := rfl
  have suffix (u : Arm64.State) :
      let out := runDecoded [cleared, .ret .lr] u
      out.mem = u.mem ∧ out.pc = u.readReg64 .lr ∧ out.sp = u.sp ∧ out.status = u.status := by
    simp [cleared, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.lr]
  rw [shape, Crypto.Poly1305.ARM64.run_append]
  obtain ⟨mem, pc, sp, live⟩ := suffix (runDecoded stores s)
  simp only [mem, pc, sp, live]
  have d0 := writes 0; have d1 := writes 1; have d2 := writes 2; have d3 := writes 3
  have d4 := writes 4; have d5 := writes 5; have d6 := writes 6; have d7 := writes 7
  simp (config := {decide := true}) [bitsliceBuffer, Arm64.Reg.x0] at d0 d1 d2 d3 d4 d5 d6 d7
  simp (config := {decide := true}) [stores, bitsliceOutputCode, runDecoded, wordState, wordRegister, bitsliceBuffer,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    Arm64.Reg.x0, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.lr, writeWords, d0, d1, d2, d3, d4, d5, d6, d7, BitVec.add_assoc]

theorem bitslice_output_status_zero (s : Arm64.State) :
    (runDecoded bitsliceOutputCode s).readReg64 .x0 = 0#64 := by
  let stores := bitsliceOutputCode.take 4
  have shape : bitsliceOutputCode = stores ++ [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr] := rfl
  rw [shape, Crypto.Poly1305.ARM64.run_append]
  generalize runDecoded stores s = u
  simp [runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.lr]

end Crypto.AES128CTR.ARM64
