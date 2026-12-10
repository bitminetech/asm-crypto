import Proofs.BlsFpFromBytes.ARMStandardCode
import Proofs.BlsFpFromBytes.Arithmetic
import Proofs.BlsFpSub.ARMEffects

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64
open Crypto.BlsFpNeg (Words subLimbs)
open Crypto.BlsFpNeg.ARM64 (armSubWord readWords)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.Curve25519Sub (subWord)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)

def numberRegs (s : State) : Words :=
  ⟨s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12,
   s.readReg64 .x13, s.readReg64 .x14⟩

def modulusRegs (s : State) : Words :=
  ⟨s.readReg64 .x2, s.readReg64 .x3, s.readReg64 .x4, s.readReg64 .x5,
   s.readReg64 .x6, s.readReg64 .x7⟩

private theorem sub_carry (a b : BitVec 64) (carry : Bool) :
    (AddWithCarry64 a (~~~b) carry).2.c = !(subWord a b (!carry)).2 :=
  (armSubWord a b carry).2

structure Comparison (s t : State) : Prop where
  carry : t.pstate.c = !(subLimbs (numberRegs s) (modulusRegs s)).2
  registers : t.regs = s.regs
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = s.pc + 24#64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem comparison_effect (s : State) : Comparison s (runDecoded compareLimbs s) := by
  constructor <;> simp (config := {decide := true})
    [compareLimbs, runDecoded, execInstWithSvc, execAddSubCarry, execAddSubShift, evalAddSub, shiftVal,
     shift64, State.readReg, State.writeReg, trace_read_write_reg64, numberRegs, modulusRegs, subLimbs,
     Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7,
     Reg.xzr, sub_carry, State.readReg64, RegFile.read, State.setPState, State.advancePC, BitVec.add_assoc]

theorem test_effect (s : State) :
    runDecoded [test] s = s.setPC (s.pc + if s.pstate.c then 68#64 else 4#64) := by
  cases condition : s.pstate.c <;>
    simp [runDecoded, test, testOffset, rejectOffset, execInstWithSvc, ConditionHolds,
          condition, State.advancePC, State.setPC]

def loadedWords (s : State) : State :=
  let w := reverseWords (readWords s.mem (s.readReg64 .x0))
  let first := ((s.writeReg64 .x9 w.w0).writeReg64 .x10 w.w1).writeReg64 .x11 w.w2
  let second := ((first.writeReg64 .x12 w.w3).writeReg64 .x13 w.w4).writeReg64 .x14 w.w5
  second.setPC (s.pc + 36#64)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem load_effect (s : State) (read : Reads s.mem (s.readReg64 .x0)) :
    runDecoded loadAndSwap s = loadedWords s := by
  have h0 := read 0
  have h1 := read 1
  have h2 := read 2
  have h3 := read 3
  have h4 := read 4
  have h5 := read 5
  simp (config := {decide := true}) [Reg.x0, State.readReg64, State.readReg, RegFile.read] at h0 h1 h2 h3 h4 h5
  simp (config := {decide := true}) [loadAndSwap, loadedWords, runDecoded, execInstWithSvc, execLdp, execDataProc1,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14,
    readWords, reverseWords, h0, h1, h2, h3, h4, h5, BitVec.add_assoc]
  try funext i
  all_goals simp_all

end Crypto.BlsFpFromBytes.StandardARM64
