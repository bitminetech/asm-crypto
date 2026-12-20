import Proofs.KzgVerifyBlobKzgProof.ARMCalcOps

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper.Follow

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage fragment_replay checkStraightLine_permitted)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.KzgVerifyBlobKzgProof.Image

open Crypto.BlsExpandMessageXmd.ARM64 (load)

open Crypto.Poly1305.ARM64 (addImm)



def prefixed (c : Calculation) (s : State) : State :=
  let b := match c with
    | .challenge =>
      ((s.writeReg64 .x3 (s.readReg64 .x26 + 288)).writeReg64 .x0
        (s.readReg64 .x20)).writeReg64 .x1 (s.readReg64 .x21)
    | .evaluate =>
      ((s.writeReg64 .x3 (s.readReg64 .x26 + 320)).writeReg64 .x1
        (s.readReg64 .x25)).writeReg64 .x0 (s.readReg64 .x26 + 288)
  (b.writeReg64 .x2 (s.readReg64 .x25 + 138240)).setPC (s.pc + 20)

theorem calc_prefix (c : Calculation) (s : State) :
    runDecoded (calcPrefix c) s = prefixed c s := by
  cases c <;> simp (config := {decide := true}) [calcPrefix,prefixed,runDecoded,addImm,move,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,
    shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.setPC,BitVec.add_assoc]
  all_goals funext r
  all_goals by_cases h : r = 2#5 <;> simp [h]

def amount : Calculation → BitVec 64
  | .challenge => 131240
  | .evaluate => 393216

def sized (c : Calculation) (s : State) := (s.writeReg64 .x9 (amount c)).setPC (s.pc + 4)

def Literal (c : Calculation) (s : State) : Prop := match c with
  | .challenge => s.mem.canRead (s.pc + 18712#64) 8 = true ∧ s.mem.read64 (s.pc + 18712#64) = 131240#64
  | .evaluate => True

theorem capacity_effect (c : Calculation) (s : State) (h : Literal c s) :
    execInstWithSvc noSyscalls (capacityOp c) s = sized c s := by
  cases c with
  | challenge =>
    change _ ∧ _ at h
    simp (config := {decide := true}) [capacityOp,arm64CapacityDelta,sized,amount,execInstWithSvc,
      execLdrLit,MemWidth.bytes,Memory.readSized,h.1,h.2,State.writeReg,State.advancePC]
    rfl
  | evaluate => rfl

def stored (s : State) :=
  (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x9))).setPC (s.pc + 4)

theorem store_effect (s : State) (grant : s.mem.canWrite (s.readReg64 .x2) 8 = true) :
    runDecoded [capacityStore] s = stored s := by
  simp (config := {decide := true}) [capacityStore,stored,runDecoded,execInstWithSvc,execStr,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,
    State.advancePC,State.setMem,State.setPC,grant]

#print axioms calc_prefix
#print axioms capacity_effect
#print axioms store_effect

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper.Follow
