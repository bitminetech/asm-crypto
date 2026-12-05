import Proofs.KzgFrInverse.ARMPowerSetup
import Proofs.KzgFrInverse.ARMProductMemory
import Proofs.KzgFrInverse.Literals

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite writeWords_outside read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)

def oneAddress (base : Word) : Word := base + BitVec.ofNat 64 arm64OneOffset

def pointAtOne : List Instr := setOne.take 3

def assignOne (s : State) : State :=
  let selected := (s.writeReg64 .x11 (s.pc + BitVec.ofNat 64 (arm64OneOffset - 0x40))).writeReg64 .x12 s.sp
  selected.setPC (s.pc + 12#64)

theorem one_pointer_effect (s : State) : runDecoded pointAtOne s = assignOne s := by
  have offset : BitVec.ofNat 64 (arm64OneOffset - 40 - 0x40) + 40#64 =
      BitVec.ofNat 64 (arm64OneOffset - 0x40) := by decide +kernel
  simp (config := {decide := true}) [pointAtOne, setOne, assignOne, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.advancePC, State.setPC, State.readReg64,
    State.writeReg64, State.readReg, State.writeReg, RegFile.read, RegFile.write, Reg.x11, Reg.x12,
    BitVec.add_assoc, offset]
  funext i
  by_cases same : i = 11#5 <;> simp [same]

theorem one_pointer (s : State) (base : Word) (pc : s.pc = base + 0x40#64) :
    (assignOne s).readReg64 .x11 = oneAddress base ∧ (assignOne s).readReg64 .x12 = s.sp ∧
      (assignOne s).pc = s.pc + 12#64 ∧ (assignOne s).sp = s.sp ∧
      (assignOne s).mem = s.mem ∧ (assignOne s).status = s.status := by
  have offset : 0x40#64 + BitVec.ofNat 64 (arm64OneOffset - 0x40) = BitVec.ofNat 64 arm64OneOffset := by
    decide +kernel
  simp (config := {decide := true}) [assignOne, oneAddress, State.setPC, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write, Reg.x11, Reg.x12, pc, BitVec.add_assoc, offset]

def copyAt (off : Word) : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .x11 off), .stp .W64 .x9 .x10 (.Offset .x12 off)]

def copiedAt (s : State) (off : Word) : State :=
  let source := s.readReg64 .x11 + off
  let dest := s.readReg64 .x12 + off
  let regs := (s.writeReg64 .x9 (s.mem.read64 source)).writeReg64 .x10 (s.mem.read64 (source + 8#64))
  (regs.setMem (copyTwo s.mem source dest)).setPC (s.pc + 8#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem copy_at_effect (s : State) (off : Word)
    (r0 : s.mem.canRead (s.readReg64 .x11 + off) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x11 + off + 8#64) 8 = true)
    (w0 : s.mem.canWrite (s.readReg64 .x12 + off) 8 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x12 + off + 8#64) 8 = true) :
    runDecoded (copyAt off) s = copiedAt s off := by
  change s.mem.canRead (s.regs.regs 11#5 + off) 8 = true at r0
  change s.mem.canRead (s.regs.regs 11#5 + off + 8#64) 8 = true at r1
  change s.mem.canWrite (s.regs.regs 12#5 + off) 8 = true at w0
  change s.mem.canWrite (s.regs.regs 12#5 + off + 8#64) 8 = true at w1
  rw [BitVec.add_assoc] at r1 w1
  simp (config := {decide := true}) [copyAt, copiedAt, copyTwo, runDecoded, execInstWithSvc, execLdp,
    execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    Memory.writeSized, MemWidth.bytes, State.setMem, State.setPC, State.advancePC, State.writeReg,
    State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x9, Reg.x10,
    Reg.x11, Reg.x12, r0, r1, w0, w1, BitVec.add_assoc]

theorem one_program : setOne = pointAtOne ++ copyAt 0 ++ copyAt 16 := rfl

theorem copied_at_registers (s : State) (off : Word) :
    (copiedAt s off).readReg64 .x11 = s.readReg64 .x11 ∧
      (copiedAt s off).readReg64 .x12 = s.readReg64 .x12 ∧
      (copiedAt s off).readReg64 .x19 = s.readReg64 .x19 ∧
      (copiedAt s off).readReg64 .x20 = s.readReg64 .x20 ∧
      (copiedAt s off).pc = s.pc + 8#64 ∧
      (copiedAt s off).sp = s.sp ∧ (copiedAt s off).status = s.status := by
  simp (config := {decide := true}) [copiedAt, State.readReg64, State.writeReg64, State.setMem,
    State.setPC, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x19, Reg.x20]

private theorem copy_start_memory (s : State) :
    (copiedAt s 0).mem = writeWords s.mem (s.readReg64 .x12) (wordAt (readLimbs s.mem (s.readReg64 .x11))) 2 := by
  change copyTwo s.mem (s.readReg64 .x11 + 0#64) (s.readReg64 .x12 + 0#64) = _
  rw [BitVec.add_zero, BitVec.add_zero, copy_two_words]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem copy_literal (s : State) (sourceValid : Region.Valid ⟨s.readReg64 .x11, 32⟩)
    (destValid : Region.Valid ⟨s.readReg64 .x12, 32⟩)
    (apart : Region.Disjoint ⟨s.readReg64 .x11, 32⟩ ⟨s.readReg64 .x12, 32⟩)
    (canRead : ReadBlock s.mem (s.readReg64 .x11)) (canWrite : WriteBlock s.mem (s.readReg64 .x12)) :
    runDecoded (copyAt 0 ++ copyAt 16) s = copiedAt (copiedAt s 0) 16 ∧
      (copiedAt (copiedAt s 0) 16).mem =
        writeLimbs s.mem (s.readReg64 .x12) (readLimbs s.mem (s.readReg64 .x11)) := by
  let t := copiedAt s 0
  have addr := copied_at_registers s 0
  have first := copy_at_effect s 0 (by simpa using canRead.first) (by simpa using canRead.second)
    (by simpa using canWrite.first) (by simpa using canWrite.second)
  have mem : t.mem = _ := copy_start_memory s
  have read0 : t.mem.canRead (t.readReg64 .x11 + 16#64) 8 = true := by
    rw [mem, show t.readReg64 .x11 = _ from addr.1]
    exact writeWords_canRead _ _ _ _ _ _ canRead.third
  have read1 : t.mem.canRead (t.readReg64 .x11 + 16#64 + 8#64) 8 = true := by
    rw [mem, show t.readReg64 .x11 = _ from addr.1, BitVec.add_assoc]
    exact writeWords_canRead _ _ _ _ _ _ canRead.fourth
  have write0 : t.mem.canWrite (t.readReg64 .x12 + 16#64) 8 = true := by
    rw [mem, show t.readReg64 .x12 = _ from addr.2.1, writeWords_canWrite]
    exact canWrite.third
  have write1 : t.mem.canWrite (t.readReg64 .x12 + 16#64 + 8#64) 8 = true := by
    rw [mem, show t.readReg64 .x12 = _ from addr.2.1, writeWords_canWrite, BitVec.add_assoc]
    exact canWrite.fourth
  have savedMem : t.mem = (copiedPair s).mem := by
    rw [mem, (pair_registers s).2.2.2.2.2, copy_two_words]
  have third := copy_preserves_remaining s sourceValid destValid apart 16 (by decide)
  have fourth := copy_preserves_remaining s sourceValid destValid apart 24 (by decide)
  have upper1 : t.mem.read64 (s.readReg64 .x11 + 16#64) = s.mem.read64 (s.readReg64 .x11 + 16#64) :=
    (congrArg (fun m : Arm64.Memory => m.read64 (s.readReg64 .x11 + 16#64)) savedMem).trans third
  have upper2 : t.mem.read64 (s.readReg64 .x11 + 24#64) = s.mem.read64 (s.readReg64 .x11 + 24#64) :=
    (congrArg (fun m : Arm64.Memory => m.read64 (s.readReg64 .x11 + 24#64)) savedMem).trans fourth
  refine ⟨?_, ?_⟩
  · rw [run_append, first]; exact copy_at_effect t 16 read0 read1 write0 write1
  · change copyTwo t.mem (t.readReg64 .x11 + 16#64) (t.readReg64 .x12 + 16#64) = _
    have join : 16#64 + 8#64 = 24#64 := by decide +kernel
    rw [copyTwo, show t.readReg64 .x11 = _ from addr.1, show t.readReg64 .x12 = _ from addr.2.1,
      BitVec.add_assoc, BitVec.add_assoc, join, upper1, upper2, mem]
    simp [writeLimbs, writeWords, wordAt, readLimbs]

end Crypto.Kzg.FrInverse.ARM64
