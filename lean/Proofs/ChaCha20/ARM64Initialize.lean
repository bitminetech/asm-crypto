import Proofs.ChaCha20.ARM64Round
import Proofs.ChaCha20.BlockMemory
import Proofs.ARM64.ImportedArithmetic
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords)
open EthLib.Cryptography.ChaCha20Poly1305 (State)

abbrev Address := BitVec 64

def frameBase (cpu : Arm64.State) : Address := cpu.sp - 32

def saveCode : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 32#12 false,
   .stp .W64 .x0 .x1 (.Offset .sp 0),
   .stp .W64 .x2 .x3 (.Offset .sp 16)]

def loadCode : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x17 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x16 .xzr .x2 .LSL 0,
   .ldr .W32 .W32 false .x12 (.Offset .x1 0),
   .ldp .W32 false .x4 .x5 (.Offset .x17 0),
   .ldp .W32 false .x6 .x7 (.Offset .x17 8),
   .ldp .W32 false .x8 .x9 (.Offset .x17 16),
   .ldp .W32 false .x10 .x11 (.Offset .x17 24),
   .ldr .W32 .W32 false .x13 (.Offset .x16 0),
   .ldp .W32 false .x14 .x15 (.Offset .x16 4),
   .moveWide .W32 .MOVZ .x0 0x7865 0,
   .moveWide .W32 .MOVK .x0 0x6170 16,
   .moveWide .W32 .MOVZ .x1 0x646e 0,
   .moveWide .W32 .MOVK .x1 0x3320 16,
   .moveWide .W32 .MOVZ .x2 0x2d32 0,
   .moveWide .W32 .MOVK .x2 0x7962 16,
   .moveWide .W32 .MOVZ .x3 0x6574 0,
   .moveWide .W32 .MOVK .x3 0x6b20 16,
   .moveWide .W64 .MOVZ .x16 10 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem initialize_decoded :
    (blockInstructions.take (roundStart / 4)).mapM decodeChunk =
      some (saveCode ++ loadCode) := by decide +kernel

private theorem stack_sub (sp : Address) :
    (Arm64.AddWithCarry64 sp 0xffffffffffffffdf#64 true).1 = sp - 32#64 :=
  addWithCarry64_sub sp 32#64

@[simp] private theorem reg_write_stack (cpu : Arm64.State) (sp : Address) (i : BitVec 5) :
    (cpu.writeReg64 .sp sp).readReg64 (.gpr i) = cpu.readReg64 (.gpr i) := by cases cpu; rfl

@[simp] private theorem read_write_stack (cpu : Arm64.State) (sp : Address) :
    (cpu.writeReg64 .sp sp).sp = sp := by cases cpu; rfl

@[simp] private theorem mem_write_stack (cpu : Arm64.State) (sp : Address) :
    (cpu.writeReg64 .sp sp).mem = cpu.mem := by cases cpu; rfl

def savedArgument (cpu : Arm64.State) (i : Nat) : Address :=
  cpu.readReg64 (.gpr (BitVec.ofNat 5 i))

def savedMemory (cpu : Arm64.State) : Arm64.Memory :=
  writeWords cpu.mem (frameBase cpu) (savedArgument cpu) 4

private theorem stack_step (cpu : Arm64.State) :
    execute (saveCode[0]!) cpu = (cpu.writeReg64 .sp (frameBase cpu)).advancePC := by
  simp [execute, saveCode, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, stack_sub, frameBase]

private theorem store_stack_pair (cpu : Arm64.State) (r s : Arm64.Reg) (off : Address)
    (aligned : cpu.spAligned = true)
    (first : cpu.mem.canWrite (cpu.sp + off) 8 = true)
    (second : cpu.mem.canWrite (cpu.sp + off + 8#64) 8 = true) :
    execute (.stp .W64 r s (.Offset .sp off)) cpu =
      (cpu.setMem ((cpu.mem.write64 (cpu.sp + off) (cpu.readReg64 r)).write64
        (cpu.sp + off + 8#64) (cpu.readReg64 s))).advancePC := by
  simp [execute, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.writeSized, aligned, first, second]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem save_effect (cpu : Arm64.State)
    (aligned : (frameBase cpu &&& 15#64 == 0#64) = true)
    (writable : ∀ i < 4, cpu.mem.canWrite (frameBase cpu + BitVec.ofNat 64 (8 * i)) 8 = true) :
    runDecoded saveCode cpu =
      ((cpu.writeReg64 .sp (frameBase cpu)).setMem (savedMemory cpu)).setPC (cpu.pc + 12#64) := by
  let frame := (cpu.writeReg64 .sp (frameBase cpu)).advancePC
  have frameSP : frame.sp = frameBase cpu := by simp [frame]
  have frameMem : frame.mem = cpu.mem := by simp [frame]
  have frameAlign : frame.spAligned = true := by simpa only [Arm64.State.spAligned, frameSP] using aligned
  have w0 : frame.mem.canWrite (frame.sp + 0#64) 8 = true := by rw [frameMem, frameSP]; exact writable 0 (by decide)
  have w1 : frame.mem.canWrite (frame.sp + 0#64 + 8#64) 8 = true := by
    rw [frameMem, frameSP, BitVec.add_zero]; exact writable 1 (by decide)
  let middle := (frame.setMem ((frame.mem.write64 frame.sp (frame.readReg64 .x0)).write64
       (frame.sp + 8#64) (frame.readReg64 .x1))).advancePC
  have middleAlign : middle.spAligned = true := by simpa [Arm64.State.spAligned, middle] using frameAlign
  have w2 : middle.mem.canWrite (middle.sp + 16#64) 8 = true := by
    simpa [middle, frameSP, frameMem] using writable 2 (by decide)
  have w3 : middle.mem.canWrite (middle.sp + 16#64 + 8#64) 8 = true := by
    simpa [middle, frameSP, frameMem, BitVec.add_assoc] using writable 3 (by decide)
  change execute (.stp .W64 .x2 .x3 (.Offset .sp 16#64))
    (execute (.stp .W64 .x0 .x1 (.Offset .sp 0#64)) (execute saveCode[0]! cpu)) = _
  rw [stack_step]
  have first : execute (.stp .W64 .x0 .x1 (.Offset .sp 0#64)) frame = middle := by
    simpa only [BitVec.add_zero, middle] using store_stack_pair frame .x0 .x1 (0#64) frameAlign w0 w1
  rw [first]
  rw [store_stack_pair middle .x2 .x3 (16#64) middleAlign w2 w3]
  simp [middle, frame, savedMemory, writeWords, savedArgument, Arm64.Reg.x0, Arm64.Reg.x1,
    Arm64.Reg.x2, Arm64.Reg.x3, BitVec.add_assoc]
  cases cpu
  simp [Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setMem,
    Arm64.State.setPC, BitVec.add_assoc]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 12000000 in
theorem load_effect (cpu : Arm64.State)
    (keyReads : ∀ i < 8, cpu.mem.canRead (cpu.readReg64 .x0 + BitVec.ofNat 64 (4 * i)) 4 = true)
    (counterRead : cpu.mem.canRead (cpu.readReg64 .x1) 4 = true)
    (nonceReads : ∀ i < 3, cpu.mem.canRead (cpu.readReg64 .x2 + BitVec.ofNat 64 (4 * i)) 4 = true) :
    let out := runDecoded loadCode cpu
    readWords out = readInitialWords cpu.mem (cpu.readReg64 .x0) (cpu.readReg64 .x2) (cpu.mem.read32 (cpu.readReg64 .x1)) ∧
    stable out = stable cpu ∧ nonvolatile out = nonvolatile cpu ∧
    out.readReg64 .x16 = 10#64 ∧ out.pc = cpu.pc + 72#64 := by
  have k0 := keyReads 0 (by decide)
  have k1 := keyReads 1 (by decide)
  have k2 := keyReads 2 (by decide)
  have k3 := keyReads 3 (by decide)
  have k4 := keyReads 4 (by decide)
  have k5 := keyReads 5 (by decide)
  have k6 := keyReads 6 (by decide)
  have k7 := keyReads 7 (by decide)
  have n0 := nonceReads 0 (by decide)
  have n1 := nonceReads 1 (by decide)
  have n2 := nonceReads 2 (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero] at k0 k1 k2 k3 k4 k5 k6 k7 n0 n1 n2
  have regSmall (i : BitVec 5) (h : i.toNat < 18) (s : Arm64.State) (v : Address) :
      nonvolatile (s.writeReg64 (.gpr i) v) = nonvolatile s :=
    nv_write_gpr s i v h
  simp (config := { decide := true }) [loadCode, runDecoded, Arm64.execInstWithSvc, Arm64.evalLogical,
    Arm64.execLdp, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized,
    Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.readReg32, Arm64.shiftVal, Arm64.shift64,
    Arm64.shift32, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
    Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17,
    BitVec.add_assoc, BitVec.truncate_eq_setWidth, k0, k1, k2, k3, k4, k5, k6, k7, counterRead, n0, n1, n2]
  all_goals
    first
    | rfl
    | exact regSmall _ (by decide) _ _
    | apply Vector.ext
      intro i hi
      have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
          i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [readWords, readInitialWords, slotReg,
          Arm64.State.readReg32, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, BitVec.truncate_eq_setWidth]

end Crypto.ChaCha20.ARM64
