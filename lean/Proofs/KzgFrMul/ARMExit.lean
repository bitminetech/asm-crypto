import Proofs.KzgFrMul.ARMLoop
import Proofs.KzgFrMul.Reduction
import Proofs.ModularAdd.ARMFlags
import Proofs.ModularAdd.ARMMemory

namespace Crypto.Kzg.FrMul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt subtract_with_borrow)
open Crypto.Poly1305.ARM64 (run_append)

def currentWords (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x7, s.readReg64 .x8, s.readReg64 .x9, s.readReg64 .x10⟩

def tableRegs (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x3, s.readReg64 .x4, s.readReg64 .x5, s.readReg64 .x6⟩

def loadForExit : List Arm64.Instr := exit.take 2
def exitSubtract : List Arm64.Instr := (exit.drop 2).take 5
def exitSelect : List Arm64.Instr := (exit.drop 7).take 4
def exitStores : List Arm64.Instr := exit.drop 11

structure ExitFrame (s t : Arm64.State) : Prop where
  target : t.readReg64 .x2 = s.readReg64 .x2
  link : t.readReg64 .lr = s.readReg64 .lr
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status

theorem ExitFrame.trans {a b c : Arm64.State} (ab : ExitFrame a b) (bc : ExitFrame b c) : ExitFrame a c :=
  ⟨bc.target.trans ab.target, bc.link.trans ab.link, bc.stack.trans ab.stack,
    bc.memory.trans ab.memory, bc.status.trans ab.status⟩

set_option maxRecDepth 8192 in
theorem load_exit (s : Arm64.State) (read : ReadBlock s.mem (s.readReg64 .x14)) :
    let out := runDecoded loadForExit s
    tableRegs out = readLimbs s.mem (s.readReg64 .x14) ∧ currentWords out = currentWords s ∧
      out.readReg64 .x11 = s.readReg64 .x11 ∧ ExitFrame s out := by
  have h0 := read.first
  have h1 := read.second
  have h2 := read.third
  have h3 := read.fourth
  simp [Arm64.Reg.x14] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [loadForExit, exit, runDecoded, tableRegs, currentWords, readLimbs,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg,
      trace_read_write_reg64, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x14, Arm64.Reg.lr,
      BitVec.add_assoc, h0, h1, h2, h3]

private theorem sub_result (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).1 = (subWord a b (!carry)).1 := by
  simpa only [Bool.not_not] using (subtract_with_borrow a b (!carry)).1

private theorem sub_cf (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).2.c = !(subWord a b (!carry)).2 := by
  simpa only [Bool.not_not] using (subtract_with_borrow a b (!carry)).2

private theorem upper_carry (carry : Bool) :
    (Arm64.AddWithCarry64 0#64 18446744073709551615#64 carry).2.c = carry := by
  cases carry <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem subtract_exit (s : Arm64.State) (zero : s.readReg64 .x11 = 0) :
    let out := runDecoded exitSubtract s
    let difference := subLimbs (currentWords s) (tableRegs s)
    tableRegs out = difference.1 ∧ currentWords out = currentWords s ∧
      out.pstate.c = !difference.2 ∧ ExitFrame s out := by
  simp only [Arm64.Reg.x11] at zero
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [exitSubtract, exit, runDecoded, Arm64.execInstWithSvc, sbcs,
      Arm64.execAddSubCarry, Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64, currentWords, tableRegs, subLimbs,
      Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.lr, zero, sub_result, sub_cf, upper_carry]

set_option maxRecDepth 8192 in
theorem choose_exit (s : Arm64.State) :
    let out := runDecoded exitSelect s
    currentWords out = (if s.pstate.c then tableRegs s else currentWords s) ∧ ExitFrame s out := by
  cases carry : s.pstate.c <;>
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [exitSelect, exit, runDecoded, Arm64.execInstWithSvc,
      Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, currentWords, tableRegs, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4,
      Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.lr, pstate_write, carry]

set_option maxRecDepth 8192 in
theorem store_exit (s : Arm64.State) (write : WriteBlock s.mem (s.readReg64 .x2)) :
    let out := runDecoded exitStores s
    out.mem = writeLimbs s.mem (s.readReg64 .x2) (currentWords s) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0 := by
  have h0 := write.first
  have h1 := write.second
  have h2 := write.third
  have h3 := write.fourth
  simp [Arm64.Reg.x2] at h0 h1 h2 h3
  simp (config := {decide := true}) [exitStores, exit, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execMoveWide, Arm64.State.writeReg, trace_read_write_reg64, clear, Arm64.Reg.x0, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Memory.writeSized, writeLimbs, Crypto.HMACSHA256.ARM64.writeWords,
    wordAt, currentWords, Arm64.Reg.x2, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3]

private theorem exit_parts (s : Arm64.State) :
    runDecoded exit s = runDecoded exitStores (runDecoded exitSelect
      (runDecoded exitSubtract (runDecoded loadForExit s))) := by
  have code : exit = ((loadForExit ++ exitSubtract) ++ exitSelect) ++ exitStores := by decide +kernel
  conv_lhs => rw [code]
  simp only [run_append]

attribute [local irreducible] runDecoded

theorem exit_serial (s : Arm64.State) (read : ReadBlock s.mem (s.readReg64 .x14))
    (zero : s.readReg64 .x11 = 0) (write : WriteBlock s.mem (s.readReg64 .x2)) :
    let out := runDecoded exit s
    let expected := reduceOnce (currentWords s) (readLimbs s.mem (s.readReg64 .x14))
    out.mem = writeLimbs s.mem (s.readReg64 .x2) expected ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = 0 := by
  let loaded := runDecoded loadForExit s
  let compared := runDecoded exitSubtract loaded
  let chosen := runDecoded exitSelect compared
  obtain ⟨constants, kept, high, loadFrame⟩ := load_exit s read
  obtain ⟨difference, actual, carry, cmpFrame⟩ := subtract_exit loaded (high.trans zero)
  obtain ⟨selected, selFrame⟩ := choose_exit compared
  let expected := subLimbs (currentWords s) (readLimbs s.mem (s.readReg64 .x14))
  have value : currentWords chosen = reduceOnce (currentWords s) (readLimbs s.mem (s.readReg64 .x14)) := by
    rw [selected, carry, actual, difference, constants, kept]
    unfold reduceOnce
    change (if !expected.2 then expected.1 else currentWords s) = _
    cases b : expected.2 <;> simp [expected, b]
  have frame : ExitFrame s chosen := (loadFrame.trans cmpFrame).trans selFrame
  have writable : WriteBlock chosen.mem (chosen.readReg64 .x2) := by rw [frame.memory, frame.target]; exact write
  obtain ⟨memory, ret, stack, status, resultStatus⟩ := store_exit chosen writable
  change (runDecoded exit s).mem = _ ∧ (runDecoded exit s).pc = _ ∧
    (runDecoded exit s).sp = _ ∧ (runDecoded exit s).status = _ ∧ (runDecoded exit s).readReg64 .x0 = _
  rw [exit_parts]
  exact ⟨by rw [memory, frame.memory, frame.target, value], ret.trans frame.link,
    stack.trans frame.stack, status.trans frame.status, resultStatus⟩

end Crypto.Kzg.FrMul.ARM64
