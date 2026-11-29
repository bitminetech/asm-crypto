import Proofs.Keccak256.ARM64Entry
import Proofs.Keccak256.LaneBytes

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords)

def afterBlock : Arm64.Instr := .cbz .W64 false .x4 0xfffffffffffffaac#64

def readDigest : List Arm64.Instr :=
  [.ldp .W64 false .x8 .x9 (.Offset .sp 0#64),
   .ldp .W64 false .x10 .x11 (.Offset .sp 16#64)]

def storeDigest : List Arm64.Instr :=
  [.stp .W64 .x8 .x9 (.Offset .x1 0#64),
   .stp .W64 .x10 .x11 (.Offset .x1 16#64)]

def epilogue : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0, .addSubImm .W64 .ADD .sp .sp 400#12 false, .ret .lr]

def returnCode : List Arm64.Instr := readDigest ++ storeDigest ++ epilogue

set_option maxRecDepth 32768 in
set_option maxHeartbeats 17000000 in
theorem return_decoded :
    [0x59c, 0x5a0, 0x5a4, 0x5a8, 0x5ac, 0x5b0, 0x5b4, 0x5b8].map decodeAt =
      (afterBlock :: returnCode).map some := by decide +kernel

set_option maxRecDepth 8192 in
theorem afterBlock_effect (cpu : Arm64.State) (base : Address) (pc : cpu.pc = base + 0x59c#64) :
    Arm64.execInstWithSvc Arm64.noSyscalls afterBlock cpu =
      cpu.setPC (base + (if cpu.readReg64 .x4 = 0#64 then 0x48 else 0x5a0)) := by
  by_cases last : cpu.readReg64 .x4 = 0#64 <;>
    simp [Arm64.execInstWithSvc, afterBlock, Arm64.State.readReg, last, pc, BitVec.add_assoc]
  all_goals cases cpu; simp [Arm64.State.advancePC, Arm64.State.setPC] at pc ⊢
  rw [pc, BitVec.add_assoc]
  rfl

def loadedDigest (cpu : Arm64.State) : Arm64.State :=
  ((((cpu.writeReg64 .x8 (cpu.mem.read64 cpu.sp)).writeReg64 .x9 (cpu.mem.read64 (cpu.sp + 8#64))).writeReg64
    .x10 (cpu.mem.read64 (cpu.sp + 16#64))).writeReg64 .x11 (cpu.mem.read64 (cpu.sp + 24#64))).setPC
      (cpu.pc + 8#64)

private theorem read_digest (cpu : Arm64.State) (access : RoundAccess cpu) :
    runRoundCode readDigest cpu = loadedDigest cpu := by
  have read0 : cpu.mem.canRead cpu.sp 8 = true := by simpa [wordAddress] using access.readable 0 (by decide)
  have read1 : cpu.mem.canRead (cpu.sp + 8#64) 8 = true := access.readable 1 (by decide)
  have read2 : cpu.mem.canRead (cpu.sp + 16#64) 8 = true := access.readable 2 (by decide)
  have read3 : cpu.mem.canRead (cpu.sp + 24#64) 8 = true := access.readable 3 (by decide)
  simp (config := { decide := true }) [readDigest, runRoundCode, loadedDigest, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, access.aligned, read0, read1, read2,
    read3, BitVec.add_assoc, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11]
  cases cpu
  simp [Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.RegFile.write, BitVec.add_assoc]

private theorem store_digest (cpu : Arm64.State)
    (buffer : ∀ i < 4, cpu.mem.canWrite (wordAddress (cpu.readReg64 .x1) i) 8 = true) :
    let word (i : Nat) := cpu.readReg64 (.gpr (BitVec.ofNat 5 (8 + i)))
    let out := runRoundCode storeDigest cpu
    out = (cpu.setMem (writeWords cpu.mem (cpu.readReg64 .x1) word 4)).setPC (cpu.pc + 8#64) := by
  have w0 : cpu.mem.canWrite (cpu.readReg64 .x1) 8 = true := by simpa [wordAddress] using buffer 0 (by decide)
  have w1 : cpu.mem.canWrite (cpu.readReg64 .x1 + 8#64) 8 = true := buffer 1 (by decide)
  have w2 : cpu.mem.canWrite (cpu.readReg64 .x1 + 16#64) 8 = true := buffer 2 (by decide)
  have w3 : cpu.mem.canWrite (cpu.readReg64 .x1 + 24#64) 8 = true := buffer 3 (by decide)
  simp (config := { decide := true }) [storeDigest, runRoundCode, Arm64.execInstWithSvc, Arm64.execStp,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Memory.writeSized, w0, w1, w2, w3, BitVec.add_assoc,
    Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, writeWords]
  cases cpu
  simp [Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem, BitVec.add_assoc]

private theorem epilogue_effect (cpu : Arm64.State) :
    runRoundCode epilogue cpu =
      ((cpu.writeReg64 .x0 0#64).writeReg64 .sp (cpu.sp + 400#64)).setPC (cpu.readReg64 .lr) := by
  simp (config := { decide := true }) [epilogue, runRoundCode, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add,
    Arm64.Reg.x0, Arm64.Reg.lr]
  cases cpu
  rfl

set_option maxRecDepth 8192 in
theorem return_effect (cpu : Arm64.State) (access : RoundAccess cpu)
    (output : ∀ i < 4, cpu.mem.canWrite (wordAddress (cpu.readReg64 .x1) i) 8 = true) :
    let out := runRoundCode returnCode cpu
    out.pc = cpu.readReg64 .lr ∧ out.sp = cpu.sp + 400#64 ∧ out.status = cpu.status ∧
      out.readReg64 .x0 = 0#64 ∧ out.mem =
        writeWords cpu.mem (cpu.readReg64 .x1) (fun i => cpu.mem.read64 (wordAddress cpu.sp i)) 4 := by
  let loaded := loadedDigest cpu
  have memory : loaded.mem = cpu.mem := rfl
  have outputPtr : loaded.readReg64 .x1 = cpu.readReg64 .x1 := by
    simp (config := { decide := true }) [loaded, loadedDigest, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.x11, Arm64.Reg.x1, Arm64.State.setPC, Arm64.State.readReg64, Arm64.RegFile.read,
      Arm64.State.writeReg64, Arm64.RegFile.write]
  have writable (i : Nat) (fits : i < 4) : loaded.mem.canWrite (wordAddress (loaded.readReg64 .x1) i) 8 = true := by
    rw [memory, outputPtr]
    exact output i fits
  have word (i : Nat) (fits : i < 4) : loaded.readReg64 (.gpr (BitVec.ofNat 5 (8 + i))) =
      cpu.mem.read64 (wordAddress cpu.sp i) := by
    interval_cases i <;>
      simp (config := { decide := true }) [loaded, loadedDigest, wordAddress, Arm64.Reg.x8, Arm64.Reg.x9,
        Arm64.Reg.x10, Arm64.Reg.x11, Arm64.State.setPC, Arm64.State.readReg64, Arm64.RegFile.read,
        Arm64.State.writeReg64, Arm64.RegFile.write]
  have recorded := writeWords_congr cpu.mem (cpu.readReg64 .x1)
    (fun i => loaded.readReg64 (.gpr (BitVec.ofNat 5 (8 + i)))) (fun i => cpu.mem.read64 (wordAddress cpu.sp i))
    4 word
  have path : runRoundCode returnCode cpu =
      runRoundCode epilogue (runRoundCode storeDigest (runRoundCode readDigest cpu)) := by
    simp only [returnCode, runRoundCode, List.foldl_append]
  dsimp only
  rw [path, read_digest cpu access, store_digest loaded writable, epilogue_effect]
  simp only [memory, outputPtr, recorded]
  cases cpu
  simp (config := { decide := true }) [loaded, loadedDigest, Arm64.State.setPC, Arm64.State.writeReg64,
    Arm64.State.setMem, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.lr,
    Arm64.RegFile.write]

end Crypto.Keccak256.ARM64
