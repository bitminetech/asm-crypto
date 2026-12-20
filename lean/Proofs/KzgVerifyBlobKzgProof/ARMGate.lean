import Proofs.KzgVerifyBlobKzgProof.ARMMoves

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)
open Crypto.KzgVerifyBlobKzgProof.Image

def capacityBranch : Instr := .bCond .CC 180

def compareSize : Instr := .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0

theorem capacity_effect (s : State) :
    execute capacityBranch (execute compareSize s) =
      (s.setPState (AddWithCarry64 (s.readReg64 .x10) (~~~s.readReg64 .x9) true).2).setPC
        (s.pc + if (s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat then 8#64 else 184#64) := by
  let flags := (AddWithCarry64 (s.readReg64 .x10) (~~~s.readReg64 .x9) true).2
  have carry : flags.c = decide ((s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat) := carry64_sub_ge _ _
  let cmp : Instr := .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0
  have compare : execute cmp s = (s.setPState flags).advancePC := by
    change ((s.writeReg64 .xzr
      (AddWithCarry64 (s.readReg64 .x10) (~~~shiftVal .W64 (s.readReg64 .x9) .LSL 0) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x10) (~~~shiftVal .W64 (s.readReg64 .x9) .LSL 0) true).2).advancePC = _
    rw [show shiftVal .W64 (s.readReg64 .x9) .LSL 0 = s.readReg64 .x9 by simp [shiftVal, shift64]]
    rfl
  change execute (.bCond .CC 180) (execute cmp s) = _
  rw [compare]
  change (if !flags.c then (s.setPState flags).setPC (s.pc + 4#64 + 180#64) else
    (s.setPState flags).setPC (s.pc + 4#64 + 4#64)) = _
  rw [carry]
  by_cases ok : (s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat <;>
    simp only [ok, decide_true, decide_false, Bool.not_true,Bool.not_false,if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl


def amount : List Instr :=
  [.bitfield .W64 .UBFM .x9 .xzr 51 50, .addSubImm .W64 .ADD .x9 .x9 512 true]

def sized (s : State) := (s.writeReg64 .x9 2097152).setPC (s.pc+8)

theorem amount_effect (s : State) : runDecoded amount s = sized s := by
  simp (config := {decide := true}) [amount,sized,runDecoded,addWithCarry64_add,execAddSubImm,
    evalAddSub,execInstWithSvc,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x9,BitVec.add_assoc]
  funext i
  by_cases h : i = 9#5 <;> simp [h]
  decide +kernel

def loadSize : Instr := .ldr .W64 .X64 false .x10 (.Offset .x23 0)

theorem load_size (s : State) (read : s.mem.canRead (s.readReg64 .x23) 8 = true) :
    execute loadSize s = (s.writeReg64 .x10 (s.mem.read64 (s.readReg64 .x23))).advancePC := by
  have grant : s.mem.canRead (s.regs.read 23#5) 8 = true := read
  simp [loadSize, execute, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.writeReg, State.readReg64,
    State.writeReg64, State.advancePC, MemWidth.bytes, Memory.readSized,grant]


def firstOps := amount ++ [loadSize, compareSize, capacityBranch]

theorem first_shape : checkStraightLine (routineImage arm64Instructions) 52 firstOps = true := by
  decide +kernel

def firstCount (s : State) := s.mem.read64 (s.readReg64 .x23)

def firstTest (s : State) :=
  let t := (sized s).writeReg64 .x10 (firstCount s)
  (t.setPState (AddWithCarry64 (firstCount s) (~~~2097152#64) true).2).setPC
    (s.pc + if 2097152 ≤ (firstCount s).toNat then 20#64 else 196#64)

theorem first_effect (s : State) (d : s.mem.canRead (s.readReg64 .x23) 8 = true) :
    runDecoded firstOps s = firstTest s := by
  rw [firstOps,run_append,amount_effect]
  change execute capacityBranch (execute compareSize (execute loadSize (sized s))) = _
  rw [load_size _ (by exact d),capacity_effect]
  change (((sized s).writeReg64 .x10 (firstCount s)).setPState
    (AddWithCarry64 (firstCount s) (~~~2097152#64) true).2).setPC
    (s.pc+8#64+4#64 + if 2097152 ≤ (firstCount s).toNat then 8#64 else 184#64) = _
  unfold firstTest
  split <;> simp only [BitVec.add_assoc] <;> rfl

def firstLog (s : State) :=
  observations s.pc s.sp (firstTest s).pc [[],[],load (s.readReg64 .x23),[]]

theorem first_events (s : State) (d : s.mem.canRead (s.readReg64 .x23) 8 = true) :
    decodedEvents firstOps s = firstLog s := by
  rw [firstLog,← first_effect s d]
  have grant : s.mem.canRead (s.regs.regs 23#5) 8 = true := d
  simp (config := {decide := true}) [firstOps,amount,loadSize,compareSize,capacityBranch,
    observations,load,runDecoded,decodedEvents,instructionObservation,dataAccesses,MemWidth.bytes,
    execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,grant,execAddSubShift,execAddSubImm,shiftVal,shift64,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.setPState,State.setPC]
  split <;> rfl

#print axioms capacity_effect
#print axioms amount_effect
#print axioms load_size
#print axioms first_shape
#print axioms first_effect
#print axioms first_events

end Crypto.Kzg.VerifyBlobKzgProof.ARM64
