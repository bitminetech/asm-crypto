import Proofs.BlsFpMul.ARMLoop
import Proofs.BlsFpMul.Words
import Proofs.BlsFpNeg.ARM64Serial
import Proofs.ModularAdd.ARMFlags
import Proofs.BlsFpSub.WordBridge

namespace Crypto.BlsFpMul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word)
open Crypto.Curve25519Sub (subWord)
open Crypto.BlsFpNeg (Words subLimbs)
open Crypto.Kzg.FrMul.ARM64 (sbcs)
open Crypto.P256.ModAdd.ARM64 (subtract_with_borrow)

def currentWords (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11,
   s.readReg64 .x12, s.readReg64 .x13, s.readReg64 .x14⟩

def tableRegs (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x3, s.readReg64 .x4, s.readReg64 .x5,
   s.readReg64 .x6, s.readReg64 .x7, s.readReg64 .x8⟩

def tableInput := Crypto.BlsFpNeg.ARM64.readWords

def loadForExit : List Arm64.Instr := exit.take 3
def exitSubtract : List Arm64.Instr := (exit.drop 3).take 7
def exitSelect : List Arm64.Instr := (exit.drop 10).take 6
def exitStores : List Arm64.Instr := (exit.drop 16).take 3

structure ExitFrame (s t : Arm64.State) : Prop where
  target : t.readReg64 .x0 = s.readReg64 .x0
  link : t.readReg64 .lr = s.readReg64 .lr
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status

theorem ExitFrame.trans {a b c : Arm64.State} (ab : ExitFrame a b) (bc : ExitFrame b c) : ExitFrame a c :=
  ⟨bc.target.trans ab.target, bc.link.trans ab.link, bc.stack.trans ab.stack,
    bc.memory.trans ab.memory, bc.status.trans ab.status⟩

set_option maxRecDepth 8192 in
theorem load_exit (s : Arm64.State) (read : TableReads s.mem (s.readReg64 .x20)) :
    let out := runDecoded loadForExit s
    tableRegs out = tableInput s.mem (s.readReg64 .x20) ∧ currentWords out = currentWords s ∧
      out.readReg64 .x15 = s.readReg64 .x15 ∧ ExitFrame s out := by
  have h0 := read.first
  have h1 := read.second
  have h2 := read.third
  have h3 := read.fourth
  have h4 := read.fifth
  have h5 := read.sixth
  simp [Arm64.Reg.x20] at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [loadForExit, exit, runDecoded, tableRegs, currentWords, tableInput, Crypto.BlsFpNeg.ARM64.readWords,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg,
      trace_read_write_reg64, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x20, Arm64.Reg.x14, Arm64.Reg.lr,
      BitVec.add_assoc, h0, h1, h2, h3, h4, h5]

private theorem sub_result (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).1 = (subWord a b (!carry)).1 := by
  simpa only [Bool.not_not, Crypto.BlsFpSub.subWord_agrees] using (subtract_with_borrow a b (!carry)).1

private theorem sub_cf (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).2.c = !(subWord a b (!carry)).2 := by
  simpa only [Bool.not_not, Crypto.BlsFpSub.subWord_agrees] using (subtract_with_borrow a b (!carry)).2

private theorem upper_carry (carry : Bool) :
    (Arm64.AddWithCarry64 0#64 18446744073709551615#64 carry).2.c = carry := by
  cases carry <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem subtract_exit (s : Arm64.State) (zero : s.readReg64 .x15 = 0) :
    let out := runDecoded exitSubtract s
    let difference := subLimbs (currentWords s) (tableRegs s)
    tableRegs out = difference.1 ∧ currentWords out = currentWords s ∧
      out.pstate.c = !difference.2 ∧ ExitFrame s out := by
  simp only [Arm64.Reg.x15] at zero
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [exitSubtract, exit, runDecoded, Arm64.execInstWithSvc, sbcs,
      Arm64.execAddSubCarry, Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64, currentWords, tableRegs, subLimbs,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x20, Arm64.Reg.lr, zero, sub_result, sub_cf, upper_carry]

set_option maxRecDepth 8192 in
theorem choose_exit (s : Arm64.State) :
    let out := runDecoded exitSelect s
    currentWords out = (if s.pstate.c then tableRegs s else currentWords s) ∧ ExitFrame s out := by
  cases carry : s.pstate.c <;>
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [exitSelect, exit, runDecoded, Arm64.execInstWithSvc,
      Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, currentWords, tableRegs, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4,
      Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x7, Arm64.Reg.x8,
      Arm64.Reg.lr, pstate_write, carry]

open Crypto.BlsFpNeg.ARM64 (writeWords nthWord)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem stores_effect (s : Arm64.State)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded exitStores s
    out.mem = writeWords s.mem (s.readReg64 .x0) (currentWords s) ∧
      out.readReg64 .lr = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status := by
  have h0 := write 0
  have h1 := write 1
  have h2 := write 2
  have h3 := write 3
  have h4 := write 4
  have h5 := write 5
  simp (config := {decide := true}) [Arm64.Reg.x0] at h0 h1 h2 h3 h4 h5
  simp (config := {decide := true}) [exitStores, exit, writeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord,
    runDecoded, currentWords, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
    Arm64.Reg.x14, Arm64.Reg.lr, BitVec.add_assoc, h0, h1, h2, h3, h4, h5]

def exitBody : List Arm64.Instr := loadForExit ++ exitSubtract ++ exitSelect ++ exitStores

theorem exit_parts : exit = exitBody ++ leaveFrame := by decide +kernel

attribute [local irreducible] runDecoded

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem exit_serial (s : Arm64.State) (read : TableReads s.mem (s.readReg64 .x20))
    (constant : tableInput s.mem (s.readReg64 .x20) = Crypto.BlsFpNeg.modulusWords)
    (zero : s.readReg64 .x15 = 0)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    let out := runDecoded exitBody s
    out.mem = writeWords s.mem (s.readReg64 .x0) (reduceOnce (currentWords s)) ∧
      out.readReg64 .lr = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status := by
  let loaded := runDecoded loadForExit s
  let compared := runDecoded exitSubtract loaded
  let chosen := runDecoded exitSelect compared
  obtain ⟨constants, kept, high, loadFrame⟩ := load_exit s read
  obtain ⟨difference, actual, carry, cmpFrame⟩ := subtract_exit loaded (high.trans zero)
  obtain ⟨selected, selFrame⟩ := choose_exit compared
  have value : currentWords chosen = reduceOnce (currentWords s) := by
    rw [selected, carry, actual, difference, constants, kept, constant]
    simp only [reduceOnce]
    generalize (subLimbs (currentWords s) Crypto.BlsFpNeg.modulusWords).2 = borrow
    cases borrow <;> rfl
  have frame : ExitFrame s chosen := (loadFrame.trans cmpFrame).trans selFrame
  have writable : ∀ i : Fin 6, chosen.mem.canWrite
      (chosen.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [frame.memory, frame.target]
    exact write
  obtain ⟨memory, ret, stack, status⟩ := stores_effect chosen writable
  simpa only [exitBody, Crypto.Poly1305.ARM64.run_append] using
    And.intro (show (runDecoded exitStores chosen).mem = _ by
      rw [memory, frame.memory, frame.target, value])
      (And.intro (ret.trans frame.link) (And.intro (stack.trans frame.stack) (status.trans frame.status)))

end Crypto.BlsFpMul.ARM64
