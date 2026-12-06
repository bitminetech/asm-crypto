import Proofs.KzgCellChallenge.ARMCode
import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported

def cellPair : List Arm64.Instr := [
  .ldp .W64 false .x10 .x11 (.PostIndex .x9 16),
  .stp .W64 .x10 .x11 (.PostIndex .x24 16),
  .addSubImm .W64 .SUBS .x12 .x12 1 false,
  .bCond .NE (-12#64)]

theorem cell_pair_site (image : Image) : decodeRange image 232 4 = some cellPair := by
  cases image <;> decide +kernel

def blockLoad (s : State) : State :=
  let src := s.readReg64 .x9
  let state := s.writeReg64 .x9 (src + 16#64)
  let state := state.writeReg64 .x10 (s.mem.read64 src)
  let state := state.writeReg64 .x11 (s.mem.read64 (src + 8#64))
  state.advancePC

def blockStore (s : State) : State :=
  let dst := s.readReg64 .x24
  let first := s.mem.write64 dst (s.readReg64 .x10)
  let after := first.write64 (dst + 8#64) (s.readReg64 .x11)
  ((s.setMem after).writeReg64 .x24 (dst + 16#64)).advancePC

theorem block_load (s : State)
    (readFirst : s.mem.canRead (s.readReg64 .x9) 8 = true)
    (readLast : s.mem.canRead (s.readReg64 .x9 + 8#64) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls
      (.ldp .W64 false .x10 .x11 (.PostIndex .x9 16)) s = blockLoad s := by
  simp [blockLoad, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.Reg.x9, readFirst, readLast]

theorem block_store (s : State)
    (writeFirst : s.mem.canWrite (s.readReg64 .x24) 8 = true)
    (writeLast : s.mem.canWrite (s.readReg64 .x24 + 8#64) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls
      (.stp .W64 .x10 .x11 (.PostIndex .x24 16)) s = blockStore s := by
  simp [blockStore, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, Arm64.Reg.x24, writeFirst, writeLast]

private theorem decrement_z (word : BitVec 64) :
    (Arm64.AddWithCarry64 word (~~~(1#64)) true).2.z = (word - 1#64 == 0#64) := by
  change ((Arm64.AddWithCarry64 word (~~~(1#64)) true).1 == 0#64) = _
  rw [addWithCarry64_sub]

def finishBlock (s : State) : State :=
  let count := s.readReg64 .x12
  let flags := (Arm64.AddWithCarry64 count (~~~(1#64)) true).2
  ((s.writeReg64 .x12 (count - 1#64)).setPState flags).setPC
    (s.pc + if count - 1#64 = 0#64 then 8 else -8)

set_option maxHeartbeats 2000000 in
theorem decrement_branches (s : State) :
    runDecoded [.addSubImm .W64 .SUBS .x12 .x12 1 false, .bCond .NE (-12#64)] s =
      finishBlock s := by
  have subEq : (Arm64.AddWithCarry64 (s.readReg64 (.gpr 12#5))
      18446744073709551614#64 true).1 = s.readReg64 (.gpr 12#5) - 1#64 :=
    addWithCarry64_sub (s.readReg64 .x12) 1#64
  have zEq : (Arm64.AddWithCarry64 (s.readReg64 (.gpr 12#5))
      18446744073709551614#64 true).2.z = (s.readReg64 (.gpr 12#5) - 1#64 == 0#64) :=
    decrement_z (s.readReg64 .x12)
  by_cases last : s.readReg64 (.gpr 12#5) - 1#64 = 0#64
  all_goals
    simp [finishBlock, runDecoded, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.execAddSubImm,
      Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x12, subEq, zEq,
      last, Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]

structure CopyBlockGrants (s : State) : Prop where
  readLow : s.mem.canRead (s.readReg64 .x9) 8 = true
  readHigh : s.mem.canRead (s.readReg64 .x9 + 8#64) 8 = true
  writeLow : s.mem.canWrite (s.readReg64 .x24) 8 = true
  writeHigh : s.mem.canWrite (s.readReg64 .x24 + 8#64) 8 = true

set_option maxRecDepth 8192 in
theorem copy_block_exec (s : State) (grants : CopyBlockGrants s) :
    runDecoded cellPair s = finishBlock (blockStore (blockLoad s)) := by
  change runDecoded [.addSubImm .W64 .SUBS .x12 .x12 1 false, .bCond .NE (-12#64)]
    (Arm64.execInstWithSvc Arm64.noSyscalls (.stp .W64 .x10 .x11 (.PostIndex .x24 16))
      (Arm64.execInstWithSvc Arm64.noSyscalls (.ldp .W64 false .x10 .x11 (.PostIndex .x9 16)) s)) = _
  rw [block_load _ grants.readLow grants.readHigh,
    block_store _ (by exact grants.writeLow) (by exact grants.writeHigh),
    decrement_branches]

structure CopyBlockResult (s out : State) : Prop where
  source : out.readReg64 .x9 = s.readReg64 .x9 + 16#64
  dest : out.readReg64 .x24 = s.readReg64 .x24 + 16#64
  count : out.readReg64 .x12 = s.readReg64 .x12 - 1#64
  other : ∀ r : Reg, r ≠ .x24 → r ≠ .x9 → r ≠ .x12 → r ≠ .x10 → r ≠ .x11 →
    out.readReg64 r = s.readReg64 r
  stack : out.sp = s.sp
  live : out.status = s.status
  pc : out.pc = s.pc + if s.readReg64 .x12 = 1#64 then 16 else 0
  memory : out.mem = (s.mem.write64 (s.readReg64 .x24) (s.mem.read64 (s.readReg64 .x9))).write64
    (s.readReg64 .x24 + 8#64) (s.mem.read64 (s.readReg64 .x9 + 8#64))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem copy_block_result (s : State) (grants : CopyBlockGrants s) :
    CopyBlockResult s (runDecoded cellPair s) := by
  rw [copy_block_exec s grants]
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, ?_, rfl⟩
  · intro r h0 h1 h2 h3 h4
    unfold finishBlock blockStore blockLoad
    cases r <;> simp_all [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPState,
      Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.x24, Arm64.Reg.x9, Arm64.Reg.x12, Arm64.Reg.x10, Arm64.Reg.x11]
  · change s.pc + 4#64 + 4#64 + (if s.readReg64 .x12 - 1#64 = 0#64 then 8 else -8) = _
    have last : s.readReg64 .x12 - 1#64 = 0#64 ↔ s.readReg64 .x12 = 1#64 := by bv_omega
    by_cases final : s.readReg64 .x12 = 1#64 <;> simp [last, final, BitVec.add_assoc]

end Crypto.Kzg.CellChallenge.ARM64
