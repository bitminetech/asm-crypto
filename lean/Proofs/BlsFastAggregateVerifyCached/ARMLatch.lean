import Proofs.BlsFastAggregateVerifyCached.ARMMovePair

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Shift

open Crypto.Baseline (Address)
open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.BlsAggregateKeys.ARM64 (copied Copied repeatPair transferTrace transfer_public copy_prefix copyPair subOne pairSource pairTarget Copying)

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate (copyWords)

open Crypto.BlsAggregateKeys.ARM64 (back_edge)
open Crypto.ARM64.Imported (addWithCarry64_sub)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)

def subtract : Instr := .addSubImm .W64 .SUBS .x26 .x26 1 false
def latchCode : List Instr := [subtract,.bCond .NE (-400#64)]

theorem latch_checked : checkStraightLine program 580 latchCode = true := by decide +kernel

def remaining (s : State) := s.readReg64 .x26 - 1#64

def lowered (s : State) :=
  let f := (Arm64.AddWithCarry64 (s.readReg64 .x26) (~~~(1#64)) true).2
  ((s.writeReg64 .x26 (remaining s)).setPState f).setPC (s.pc+4#64)

def latched (s : State) := (lowered s).setPC (s.pc + if remaining s = 0#64 then 8#64 else -396#64)

theorem lower_effect (s : State) : runDecoded [subtract] s = lowered s := by
  simp (config := {decide := true}) [subtract,remaining,lowered,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,State.setPC,State.setPState,RegFile.read,
    RegFile.write]
  have h : (AddWithCarry64 (s.regs.regs 26#5) 18446744073709551614#64 true).1 = s.regs.regs 26#5 - 1#64 := addWithCarry64_sub _ 1#64
  simp only [h]

theorem lower_z (s : State) : (lowered s).pstate.z = (remaining s == 0#64) := by
  simp [lowered,State.setPC,State.setPState,remaining,AddWithCarry64,BitVec.truncate_eq_setWidth,BitVec.setWidth_add]
  bv_kernel

theorem latch_effect (s : State) : runDecoded latchCode s = latched s := by
  change runDecoded [.bCond .NE (-400#64)] (runDecoded [subtract] s) = _
  rw [lower_effect,back_edge,latched]
  simp only [lower_z,beq_iff_eq]
  split <;> simp only [lowered,State.setPC,BitVec.add_assoc] <;> rfl

def latchTrace (s : State) := observations s.pc s.sp (latched s).pc [[]]

theorem latch_obs (s : State) : decodedEvents latchCode s = latchTrace s := by
  unfold latchTrace
  rw [← latch_effect]
  simp (config := {decide := true}) [latchCode,subtract,observations,decodedEvents,runDecoded,
    instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,State.setPState,ConditionHolds]
  all_goals split <;> rfl

theorem latch_path (s : State) {base : Address} (pc : s.pc = base+580#64)
    (code : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (latchTrace s) (latched s) := by
  rw [← latch_obs,← latch_effect]
  exact segment latch_checked pc code (by rw [latch_effect];exact live)

#print axioms latch_checked
#print axioms lower_effect
#print axioms lower_z
#print axioms latch_effect
#print axioms latch_obs
#print axioms latch_path

end Crypto.BlsFastAggregateVerifyCached.ARM64.Shift
