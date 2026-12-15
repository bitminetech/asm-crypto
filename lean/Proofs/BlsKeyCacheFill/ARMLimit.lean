import Proofs.BlsKeyCacheFill.ARMBounds

namespace Crypto.BlsKeyCacheFill.ARM64
open Crypto.ARM64.Imported
open Arm64 (State Instr)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Mul.ARM64 (mov)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def total (s : State) := s.readReg64 .x20 + s.readReg64 .x2
def added (s : State) :=
  (s.writeReg64 .x21 (total s)).setPState (Arm64.AddWithCarry64 (s.readReg64 .x20) (s.readReg64 .x2) false).2

theorem sum_effect (s : State) :
    runDecoded sumGate s =
      (added s).setPC (s.pc + if total s < s.readReg64 .x20 then 16#64 else 8#64) := by
  rw [bounds_bytes.2.1]
  simp (config := {decide := true}) [runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubShift,
    Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write,
    State.setPC,State.advancePC,Arm64.ConditionHolds,added,total,addWithCarry64_add,carry_add,
    BitVec.add_assoc]
  split <;> rfl

def compared (s : State) :=
  s.setPState (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~s.readReg64 .x9) true).2

theorem compare_effect (s : State) :
    runDecoded compareCount s =
      (compared s).setPC (s.pc + if s.readReg64 .x21 ≤ s.readReg64 .x9 then 12#64 else 8#64) := by
  rw [bounds_bytes.2.2.1]
  simp (config := {decide := true}) [runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubShift,
    Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write,
    State.setPC,State.advancePC,compared,lower_same,BitVec.add_assoc]
  split <;> rfl

theorem clip_effect (s : State) :
    runDecoded clipEnd s = (s.writeReg64 .x21 (s.readReg64 .x9)).advancePC := by
  rw [bounds_bytes.2.2.2.1]
  simp (config := {decide := true}) [runDecoded,mov,Arm64.execInstWithSvc,
    Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC]

def boundsCode (s : State) := sumGate ++ if total s < s.readReg64 .x20 then clipEnd else
  compareCount ++ if total s ≤ s.readReg64 .x9 then [] else clipEnd

structure Bounded (s t : State) : Prop where
  pc : t.pc = s.pc + 20#64
  mem : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  keys : t.readReg64 .x19 = s.readReg64 .x19
  first : t.readReg64 .x20 = s.readReg64 .x20
  cache : t.readReg64 .x22 = s.readReg64 .x22
  bound : t.readReg64 .x21 = clipped (s.readReg64 .x20) (s.readReg64 .x2) (s.readReg64 .x9)

theorem bounds_effect (s : State) : Bounded s (runDecoded (boundsCode s) s) := by
  rw [boundsCode,run_append,sum_effect]
  by_cases ov : total s < s.readReg64 .x20
  · rw [if_pos ov,if_pos ov,clip_effect]
    exact ⟨by change s.pc + 16#64 + 4#64 = _;simp [BitVec.add_assoc],rfl,rfl,rfl,rfl,rfl,rfl,
      by unfold clipped; unfold total at ov; rw [if_pos ov];rfl⟩
  · rw [if_neg ov,if_neg ov,run_append,compare_effect]
    let t := (added s).setPC (s.pc + 8#64)
    have b : t.readReg64 .x21 = total s := rfl
    have c : t.readReg64 .x9 = s.readReg64 .x9 := rfl
    rw [b,c]
    have eq : clipped (s.readReg64 .x20) (s.readReg64 .x2) (s.readReg64 .x9) =
        if total s ≤ s.readReg64 .x9 then total s else s.readReg64 .x9 := by
      unfold clipped
      exact if_neg ov
    by_cases ok : total s ≤ s.readReg64 .x9
    · rw [if_pos ok,if_pos ok]
      exact ⟨by change s.pc + 8#64 + 12#64 = _;rw [BitVec.add_assoc];rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        by rw [eq,if_pos ok];rfl⟩
    · rw [if_neg ok,if_neg ok,clip_effect]
      exact ⟨by change s.pc + 8#64 + 8#64 + 4#64 = _;simp [BitVec.add_assoc],rfl,rfl,rfl,rfl,rfl,rfl,
        by rw [eq,if_neg ok];rfl⟩

end Crypto.BlsKeyCacheFill.ARM64
