import Proofs.BlsFastAggregateVerifyCached.ARMAdded
import Proofs.BlsAggregateKeys.ARMMoveTrace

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
def copyStart : List Instr := [Crypto.Poly1305.ARM64.addImm .x9 .sp 144,
  Crypto.Poly1305.ARM64.addImm .x10 .sp 0,.moveWide .W64 .MOVZ .x11 9 0]
theorem vector_start (s : State) :
    let t := runDecoded copyStart s
    pairSource t = s.sp + 144#64 ∧ pairTarget t = s.sp ∧ t.readReg64 .x11 = 9#64 ∧
    t.pc = s.pc + 12#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 := by
  simp (config := {decide := true}) [copyStart,pairSource,pairTarget,runDecoded,execInstWithSvc,
    Crypto.Poly1305.ARM64.addImm,execMoveWide,execAddSubImm,evalAddSub,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,RegFile.read,
    RegFile.write,Crypto.ARM64.Imported.addWithCarry64_add,BitVec.add_assoc]

def moving (s : State) := runDecoded copyStart s
def moved (s : State) := copied (moving s) 9
def moveTrace (s : State) := decodedEvents copyStart s ++ transferTrace (moving s) 9

def Stable (s t : State) : Prop :=
  t.readReg64 .x19 = s.readReg64 .x19 ∧
  t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧
  t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧
  t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25 ∧
  t.readReg64 .x26 = s.readReg64 .x26 ∧
  t.readReg64 .x18 = s.readReg64 .x18 ∧
  t.vregs = s.vregs ∧
  t.fpsr = s.fpsr ∧
  t.tpidrEl0 = s.tpidrEl0

theorem Stable.trans {s t u : State} (p : Stable s t) (q : Stable t u) : Stable s u := by
  rcases p with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩
  rcases q with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩
  exact ⟨b0.trans a0,
    b1.trans a1,
    b2.trans a2,
    b3.trans a3,
    b4.trans a4,
    b5.trans a5,
    b6.trans a6,
    b7.trans a7,
    b8.trans a8,
    b9.trans a9,
    b10.trans a10,
    b11.trans a11⟩

theorem start_stable (s : State) : Stable s (moving s) := by
  unfold Stable moving
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pair_stable (s : Arm64.State)
    (readLow : s.mem.canRead (pairSource s) 8 = true)
    (readHigh : s.mem.canRead (pairSource s + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (pairTarget s) 8 = true)
    (writeHigh : s.mem.canWrite (pairTarget s + 8#64) 8 = true) :
    Stable s (runDecoded copyPair s) := by
  unfold Stable
  simp (config := {decide := true}) [pairSource, pairTarget, Arm64.State.readReg64, Arm64.RegFile.read] at readLow readHigh writeLow writeHigh
  simp (config := {decide := true}) [copyPair, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.Reg.x9, Arm64.Reg.x10,
    readLow, readHigh, writeLow, writeHigh]



theorem branch_stable (s : State) : Stable s (runDecoded [subOne,.bCond .NE (-12#64)] s) := by
  have branch (u : State) : Stable u (runDecoded [.bCond .NE (-12#64)] u) := by
    cases h : u.pstate.z <;> simp [Stable,runDecoded,execInstWithSvc,ConditionHolds,h,State.advancePC,State.setPC,State.readReg64]
  have lower : Stable s (runDecoded [subOne] s) := by
    simp (config := {decide := true}) [Stable,subOne,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
      State.readReg64,State.writeReg,State.writeReg64,State.advancePC,State.setPState,RegFile.read,RegFile.write]
  exact lower.trans (branch _)

theorem cycle_stable {s : State} (proof : Copying s) (n : Nat) (fit : n < 9) :
    Stable (copied s n) (copied s (n+1)) := by
    let mid := copied s n
    have old := proof.proved n (by omega)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have fitLow : 2 * n < 2 * 9 := by omega
    have fitHigh : 2 * n + 1 < 2 * 9 := by omega
    have rl : mid.mem.canRead (pairSource mid) 8 = true := by
      rw [old.memory, old.source, ← lo]
      exact writeWords_canRead _ _ _ _ _ _ (proof.read ⟨2 * n, fitLow⟩)
    have rh : mid.mem.canRead (pairSource mid + 8#64) 8 = true := by
      rw [old.memory, old.source, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi]
      exact writeWords_canRead _ _ _ _ _ _ (proof.read ⟨2 * n + 1, fitHigh⟩)
    have wl : mid.mem.canWrite (pairTarget mid) 8 = true := by
      rw [old.memory, old.target, ← lo, copyWords, writeWords_canWrite]
      exact proof.write ⟨2 * n, fitLow⟩
    have wh : mid.mem.canWrite (pairTarget mid + 8#64) 8 = true := by
      rw [old.memory, old.target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi, copyWords, writeWords_canWrite]
      exact proof.write ⟨2 * n + 1, fitHigh⟩
    exact (pair_stable mid rl rh wl wh).trans (branch_stable _)

theorem copy_stable (s : State) (proof : Copying (moving s)) (n : Nat) (hn : n ≤ 9) :
    Stable s (copied (moving s) n) := by
  induction n with
  | zero => exact start_stable s
  | succ n ih => exact (ih (by omega)).trans (cycle_stable proof n (by omega))

#print axioms vector_start
#print axioms Stable.trans
#print axioms start_stable
#print axioms pair_stable
#print axioms branch_stable
#print axioms cycle_stable
#print axioms copy_stable

end Crypto.BlsFastAggregateVerifyCached.ARM64.Shift
