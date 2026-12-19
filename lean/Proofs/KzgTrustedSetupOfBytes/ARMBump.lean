import Proofs.KzgTrustedSetupOfBytes.ARMTest

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Wrapper

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage fragment_replay checkStraightLine_permitted)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.KzgTrustedSetupOfBytes.Image

open Crypto.BlsExpandMessageXmd.ARM64 (load)

def bumpOps (c : Series) : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x24 1 false,
   match c with
   | .second => .addSubImm .W64 .SUBS .xzr .x24 65 false
   | _ => .addSubImm .W64 .SUBS .xzr .x24 1 true,
   .bCond .CC (BitVec.ofNat 64 (loopPC c) - BitVec.ofNat 64 (bumpPC c + 8))]

theorem bump_checked (c : Series) :
    checkStraightLine (routineImage arm64Instructions) (bumpPC c) (bumpOps c) = true := by
  cases c <;> decide +kernel

def bumped (c : Series) (s : State) :=
  let n := s.readReg64 .x24 + 1#64
  let t := (s.writeReg64 .x24 n).setPState (AddWithCarry64 n (~~~BitVec.ofNat 64 c.count) true).2
  t.setPC (s.pc + if n.toNat < c.count then
    BitVec.ofNat 64 (loopPC c) - BitVec.ofNat 64 (bumpPC c) else 12#64)

theorem bump_effect (c : Series) (s : State) :
    runDecoded (bumpOps c) s = bumped c s := by
  have lo (a b : BitVec 64) :
      ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
    rw [ConditionHolds,carry64_sub_ge]
    apply Bool.eq_iff_iff.mpr
    simp
  cases c <;> simp (config := {decide := true}) [bumpOps,bumped,runDecoded,bumpPC,loopPC,
    Series.count,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.setPState,
    State.advancePC,State.setPC,addWithCarry64_add,BitVec.add_assoc]
  all_goals
    first
    | have h := lo (s.readReg64 .x24+1#64) 4096#64
      simp (config := {decide := true}) [State.readReg64,RegFile.read] at h
      rw [h]
    | have h := lo (s.readReg64 .x24+1#64) 65#64
      simp (config := {decide := true}) [State.readReg64,RegFile.read] at h
      rw [h]
    simp only [decide_eq_true_eq]
    split <;> rfl

def bumpLog (c : Series) (s : State) := observations s.pc s.sp (bumped c s).pc [[],[]]

theorem bump_events (c : Series) (s : State) : decodedEvents (bumpOps c) s = bumpLog c s := by
  rw [bumpLog,← bump_effect]
  cases c <;> simp (config := {decide := true}) [bumpOps,observations,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,
    State.writeReg,State.writeReg64,State.advancePC,State.setPState,State.setPC]
  all_goals split <;> rfl

theorem bump_linked {base : BitVec 64} (c : Series) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (bumpPC c))
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (bumpLog c s) (bumped c s) := by
  obtain ⟨ev,run⟩ := fragment_replay (bump_checked c) pc image (by rw [bump_effect]; exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted (bump_checked c))
  rw [replay_observes run,bump_events,bump_effect] at path
  exact path

#print axioms bump_checked
#print axioms bump_effect
#print axioms bump_events
#print axioms bump_linked

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Wrapper
