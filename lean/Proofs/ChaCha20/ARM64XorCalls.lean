import Proofs.ChaCha20.ARM64Block
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (enteredState enter_code restoreCode restoreState return_code)

private def move (w : Arm64.Width) (dst src : Arm64.Reg) : Arm64.Instr :=
  .logicalShift w .ORR dst .xzr src .LSL 0

def xorArgs : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 80#12 false,
   move .W64 .x19 .x0, move .W64 .x20 .x1, move .W32 .x21 .x2,
   move .W64 .x22 .x3, move .W64 .x23 .x4, move .W64 .x24 .x5]

def xorSetup : List Arm64.Instr := Crypto.HMACSHA256.ARM64.saveCode 96#64 ++ xorArgs

def xorPrefix : List Arm64.Instr :=
  [.ldr .W32 .W32 false .x2 (.Offset .x2 0#64), .ldr .W64 .W64 false .x9 (.Offset .x4 0#64),
   .logicalShift .W64 .ORR .x4 .xzr .x5 .LSL 0,
   .logicalShift .W64 .ORR .x5 .xzr .x9 .LSL 0]

def xorLinkedSetup : List Arm64.Instr :=
  Crypto.HMACSHA256.ARM64.saveCode 96#64 ++ xorPrefix ++ xorArgs

def xorSuccess : Arm64.Instr := .moveWide .W64 .MOVZ .x0 0 0

def xorExit : List Arm64.Instr := xorSuccess :: .addSubImm .W64 .ADD .sp .sp 80#12 false :: restoreCode 96#64

def blockArgs : List Arm64.Instr :=
  [move .W64 .x0 .x19, .str .W32 .x21 (.Offset .sp 64#64),
   .addSubImm .W64 .ADD .x1 .sp 64#12 false, move .W64 .x2 .x20,
   .addSubImm .W64 .ADD .x3 .sp 0#12 false]

def blockCallSite : Nat := xorBodyOffset + 0x50

def inputGuard : List Arm64.Instr := [.cbz .W64 false .x24 120#64]

def nextSlice : List Arm64.Instr :=
  [.addSubImm .W32 .ADD .x21 .x21 1#12 false,
   .addSubImm .W64 .SUBS .xzr .x24 64#12 false,
   .bCond .CC 52#64]

def backToInputGuard : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x22 .x22 64#12 false,
   .addSubImm .W64 .ADD .x23 .x23 64#12 false,
   .addSubImm .W64 .SUB .x24 .x24 64#12 false,
   .b (-84#64)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 25000000 in
theorem xor_fragments :
    checkFragment xorOffset xorLinkedSetup = true ∧
    checkFragment (xorBodyOffset + 0x38) inputGuard = true ∧
    checkFragment (xorBodyOffset + 0x3c) blockArgs = true ∧
    decodeOffset blockCallSite = some callBlock ∧
    checkFragment (xorBodyOffset + 0x54) nextSlice = true ∧
    checkFragment (xorBodyOffset + 0x80) backToInputGuard = true ∧
    checkFragment (xorBodyOffset + 0xb0) xorExit = true := by
  decide +kernel

private theorem sub_80 (x : Address) :
    (Arm64.AddWithCarry64 x 0xffffffffffffffaf#64 true).1 = x - 80#64 :=
  addWithCarry64_sub x 80#64

def installXorArgs (s : Arm64.State) : Arm64.State :=
  let a := (s.writeReg64 .sp (s.sp - 80#64)).writeReg64 .x19 (s.readReg64 .x0)
  let b := (a.writeReg64 .x20 (s.readReg64 .x1)).writeReg32 .x21 (s.readReg32 .x2)
  let c := (b.writeReg64 .x22 (s.readReg64 .x3)).writeReg64 .x23 (s.readReg64 .x4)
  (c.writeReg64 .x24 (s.readReg64 .x5)).setPC (s.pc + 28#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem xor_args_effect (cpu : Arm64.State) :
    runDecoded xorArgs cpu = installXorArgs cpu := by
  simp (config := { decide := true }) [xorArgs, installXorArgs, move, runDecoded, Arm64.execInstWithSvc,
    Arm64.evalAddSub, sub_80, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg32, Arm64.State.writeReg32, Arm64.shiftVal, Arm64.shift64, Arm64.shift32,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24,
    BitVec.truncate_eq_setWidth]
  cases cpu
  simp [Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.readReg32,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem xor_setup_effect (cpu : Arm64.State)
    (aligned : cpu.spAligned = true)
    (frameAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64)
    (save : ∀ i : Fin 12, cpu.mem.canWrite (cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded xorSetup cpu = installXorArgs (enteredState cpu 96#64) := by
  rw [xorSetup, run_append, enter_code _ _ aligned frameAligned save, xor_args_effect]

def installBlockArgs (s : Arm64.State) : Arm64.State :=
  let t := (s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 (s.sp + 64#64)
  let u := (t.writeReg64 .x2 (s.readReg64 .x20)).writeReg64 .x3 s.sp
  { u.setPC (s.pc + 20#64) with mem := s.mem.write32 (s.sp + 64#64) (s.readReg32 .x21) }

theorem block_args_effect (cpu : Arm64.State) (aligned : cpu.spAligned = true)
    (write : cpu.mem.canWrite (cpu.sp + 64#64) 4 = true) :
    runDecoded blockArgs cpu = installBlockArgs cpu := by
  simp (config := { decide := true }) [blockArgs, installBlockArgs, move, runDecoded, aligned, write,
    Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.evalAddSub, Arm64.execStr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized, Arm64.State.setMem, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg32,
    Arm64.shiftVal, Arm64.shift32, Arm64.shift64, Arm64.Reg.x0, Arm64.Reg.x1,
    Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21]
  cases cpu
  simp [Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.readReg32,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem enter_block (cpu : Arm64.State) :
    execute callBlock cpu = (cpu.writeReg64 .lr (cpu.pc + 4#64)).setPC (cpu.pc - 784#64) := by
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem block_target {base : Address} (cpu : Arm64.State)
    (atCall : cpu.pc = base + BitVec.ofNat 64 blockCallSite) :
    (execute callBlock cpu).pc = base ∧
    (execute callBlock cpu).readReg64 .lr = base + BitVec.ofNat 64 (blockCallSite + 4) := by
  rw [enter_block, pc_set_pc, reg_set_pc, Arm64.Reg.lr, reg_write_gpr]
  simp (config := { decide := true }) [atCall, blockCallSite, xorBodyOffset, xorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem return_xor (cpu : Arm64.State)
    (aligned : ((cpu.sp + 80#64) &&& 15#64 == 0#64) = true)
    (grants : ∀ i : Fin 12, cpu.mem.canRead (cpu.sp + 80#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded xorExit cpu =
      restoreState (((cpu.writeReg64 .x0 0#64).advancePC.writeReg64 .sp (cpu.sp + 80#64)).advancePC) 96#64 := by
  let mid := ((cpu.writeReg64 .x0 0#64).advancePC.writeReg64 .sp (cpu.sp + 80#64)).advancePC
  have shape : execute (.addSubImm .W64 .ADD .sp .sp 80#12 false) (execute xorSuccess cpu) = mid := by
    simp [xorSuccess, execute, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.writeReg, addWithCarry64_add, mid]
  have midSP : mid.sp = cpu.sp + 80#64 := by cases cpu; rfl
  have midMem : mid.mem = cpu.mem := by cases cpu; rfl
  change runDecoded (restoreCode 96#64) (execute (.addSubImm .W64 .ADD .sp .sp 80#12 false) (execute xorSuccess cpu)) = _
  rw [shape]
  apply return_code
  · simpa only [Arm64.State.spAligned, midSP] using aligned
  · simpa only [midMem, midSP] using grants

end Crypto.ChaCha20.ARM64
