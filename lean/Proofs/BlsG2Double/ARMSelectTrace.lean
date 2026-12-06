import Proofs.BlsG2Double.ARMSelectPath
import Proofs.BlsG1Double.ARMSelectTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG2Double.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsG1Double.ARM64 (pairEvents observation)
open Crypto.ChaCha20.ARM64 (execute)

private def decrement : Instr := .addSubImm .W64 .SUB .x14 .x14 1#12 false

private theorem decrement_observation (s : State) :
    instructionObservation decrement s = observation s.pc s.sp [] := by
  simp [decrement, instructionObservation, observation, dataAccesses, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC]

theorem pair_trace (s : State)
    (loA : s.mem.canRead (original s) 8 = true) (hiA : s.mem.canRead (original s + 8#64) 8 = true)
    (loB : s.mem.canRead (computed s) 8 = true) (hiB : s.mem.canRead (computed s + 8#64) 8 = true)
    (loD : s.mem.canWrite (target s) 8 = true) (hiD : s.mem.canWrite (target s + 8#64) 8 = true) :
    decodedEvents selectPair s = pairEvents s.pc s.sp (original s) (computed s) (target s) ++
      [observation (s.pc + 20#64) s.sp []] := by
  have split : selectPair = BlsG1Double.ARM64.selectPair ++ [decrement] := rfl
  rw [split, decodedEvents_append, BlsG1Double.ARM64.pair_trace s loA hiA loB hiB loD hiD]
  have step := BlsG1Double.ARM64.select_pair s loA hiA loB hiB loD hiD
  change pairEvents s.pc s.sp (original s) (computed s) (target s) ++
    [instructionObservation decrement (runDecoded BlsG1Double.ARM64.selectPair s)] = _
  rw [decrement_observation, step.pc, step.sp]

theorem branch_public {a b : State} (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (counter : a.readReg64 .x14 = b.readReg64 .x14) :
    instructionObservation selectBack a = instructionObservation selectBack b := by
  have stackA := (branch_keeps a).stack
  have stackB := (branch_keeps b).stack
  have nextPC : (execute selectBack a).pc = (execute selectBack b).pc := by
    rw [loop_execute, loop_execute, counter]
    by_cases zero : b.readReg64 .x14 = 0#64
    · rw [if_pos zero, if_pos zero]
      exact congrArg (· + 4#64) pc
    · rw [if_neg zero, if_neg zero]
      exact congrArg (· + 18446744073709551592#64) pc
  change ⟨a.pc, (execute selectBack a).pc, a.sp, (execute selectBack a).sp, dataAccesses selectBack a⟩ =
    (⟨b.pc, (execute selectBack b).pc, b.sp, (execute selectBack b).sp, dataAccesses selectBack b⟩ :
      InstructionObservation)
  rw [pc, sp, nextPC, stackA, stackB, sp]
  rfl

structure PublicCursors (a b : State) : Prop where
  pc : a.pc = b.pc
  stack : a.sp = b.sp
  source : original a = original b
  prepared : computed a = computed b
  destination : target a = target b

private theorem trace_replay {image : Arm64.Program} {ops : List Instr} {s t : State}
    {events : List InstructionObservation} (r : Replay image s ops events t) :
    events = decodedEvents ops s := by
  induction r with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

theorem selection_public {base : Word} {a b : State} {n : Nat}
    (rightsA : SelectionRights a) (rightsB : SelectionRights b)
    (countA : a.readReg64 .x14 = 18#64) (countB : b.readReg64 .x14 = 18#64)
    (same : PublicCursors a b) (fits : n ≤ 18)
    {e f : List InstructionObservation}
    (one : SelectionRoute base a n e) (two : SelectionRoute base b n f) : e = f := by
  induction one generalizing f with
  | nil => cases two; rfl
  | @cons k before body prior step ih =>
    cases two with
    | cons later other =>
      let am := runDecoded (pairs k) a
      let bm := runDecoded (pairs k) b
      have ca : Selected a am k := selection a rightsA countA k (by omega)
      have cb : Selected b bm k := selection b rightsB countB k (by omega)
      have pc : am.pc = bm.pc := by rw [ca.pc, cb.pc, same.pc]
      have sp : am.sp = bm.sp := ca.sp.trans (same.stack.trans cb.sp.symm)
      have src : original am = original bm := by rw [ca.original, cb.original, same.source]
      have dst : target am = target bm := by rw [ca.target, cb.target, same.destination]
      have tmp : computed am = computed bm := by rw [ca.computed, cb.computed, same.prepared]
      obtain ⟨a0, a1, a2, a3, a4, a5⟩ := selection_windows rightsA ca (by omega)
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := selection_windows rightsB cb (by omega)
      have x := select_pair am a0 a1 a2 a3 a4 a5
      have y := select_pair bm b0 b1 b2 b3 b4 b5
      rw [ih (by omega) later, trace_replay step, trace_replay other,
        pair_trace am a0 a1 a2 a3 a4 a5, pair_trace bm b0 b1 b2 b3 b4 b5, pc, sp, src, dst, tmp,
        branch_public (a := runDecoded selectPair am) (b := runDecoded selectPair bm)
          (by rw [x.pc, y.pc, pc]) (by rw [x.sp, y.sp, sp])
          (by rw [x.counter, y.counter, ca.counter, cb.counter])]

end Crypto.BlsG2Double.ARM64
