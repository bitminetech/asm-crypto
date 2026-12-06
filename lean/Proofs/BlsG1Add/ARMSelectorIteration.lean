import Proofs.BlsG1Add.ARMSelectorLoopStep
import Proofs.BlsG1Double.SelectMemory

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copiedRegion)

inductive Candidate
  | first | second | generic | doubled | infinity
  deriving DecidableEq

def Candidate.address (which : Candidate) (s : State) : Word :=
  match which with
  | .first => originalFirst s
  | .second => originalSecond s
  | .generic => generalCandidate s
  | .doubled => doubleCandidate s
  | .infinity => infinityCandidate s

def selectedCandidate (s : State) : Candidate :=
  select (s.readReg64 .x7 != 0) (s.readReg64 .x6 != 0)
    (s.readReg64 .x5 != 0) (s.readReg64 .x4 != 0)
    .first .second .generic .doubled .infinity

theorem select_word (s : State) (off : Word) :
    selectWord s off = s.mem.read64 ((selectedCandidate s).address s + off) := by
  exact (map_select (fun c : Candidate => s.mem.read64 (c.address s + off)) _ _ _ _
    .first .second .generic .doubled .infinity).symm

structure IterationRights (s : State) : Prop where
  reads : ∀ which : Candidate, PairReads s.mem (which.address s)
  writes : PairWrites s.mem (destination s)

def iteration (s : State) : State := runDecoded selectionIteration s

structure IterationFacts (s t : State) : Prop where
  memory : t.mem = (s.mem.write64 (destination s) (selectWord s 0#64)).write64
      (destination s + 8#64) (selectWord s 8#64)
  candidates : ∀ which : Candidate, which.address t = which.address s + 16#64
  target : destination t = destination s + 16#64
  pc : t.pc = if s.readReg64 .x12 = 1#64 then s.pc + 80#64 else s.pc
  sp : t.sp = s.sp
  counter : t.readReg64 .x12 = s.readReg64 .x12 - 1#64
  choice : selectedCandidate t = selectedCandidate s
  ret : t.readReg64 .lr = s.readReg64 .lr
  live : t.status = s.status

private theorem keep_after_counter (s : State) (i : BitVec 5) (notCounter : i ≠ 12#5) (pc : Word) :
    ((s.writeReg64 .x12 (s.readReg64 .x12 - 1#64)).setPC pc).readReg64 (.gpr i) =
      s.readReg64 (.gpr i) := by
  simp [State.setPC, State.writeReg64, State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, notCounter]

theorem iteration_effect (s : State) (rights : IterationRights s) : IterationFacts s (iteration s) := by
  let t := runDecoded selectionPair s
  have pair : PairEffect s t := pair_effect s (rights.reads .first) (rights.reads .second)
    (rights.reads .generic) (rights.reads .doubled) (rights.reads .infinity) rights.writes
  have run : iteration s = (t.writeReg64 .x12 (t.readReg64 .x12 - 1#64)).setPC
      (nextSelectionPC t.pc (t.readReg64 .x12)) := by
    change runDecoded (selectionPair ++ branchTail) s = _
    rw [run_append, branch_tail]
  rw [run]
  refine ⟨pair.memory, ?_, ?_, ?_, pair.sp, ?_, ?_, ?_, pair.live⟩
  · intro c
    cases c
    · exact pair.first
    · exact pair.second
    · exact pair.generic
    · exact pair.doubled
    · exact pair.infinity
  · exact pair.target
  · change nextSelectionPC t.pc (t.readReg64 .x12) = _
    simp [pair.pc, pair.counter, nextSelectionPC, BitVec.add_assoc, BitVec.add_sub_cancel]
  · simp [State.setPC, State.writeReg64, State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]
    exact pair.counter
  · have e4 := keep_after_counter t 4#5 (by decide) (nextSelectionPC t.pc (t.readReg64 .x12))
    have e5 := keep_after_counter t 5#5 (by decide) (nextSelectionPC t.pc (t.readReg64 .x12))
    have e6 := keep_after_counter t 6#5 (by decide) (nextSelectionPC t.pc (t.readReg64 .x12))
    have e7 := keep_after_counter t 7#5 (by decide) (nextSelectionPC t.pc (t.readReg64 .x12))
    rw [selectedCandidate, selectedCandidate]
    change @select Candidate (_ != 0) (_ != 0) (_ != 0) (_ != 0) .first .second .generic .doubled .infinity = _
    rw [e4, e5, e6, e7, pair.sameS, pair.sameU, pair.secondInfinity, pair.firstInfinity]
  · exact pair.ret

end Crypto.BlsG1Add.ARM64
