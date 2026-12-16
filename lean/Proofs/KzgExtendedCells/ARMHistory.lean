import Proofs.KzgExtendedCells.ARMResult
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Arm64 (State Reg)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canWrite)
open Crypto.ARM64.Imported (CPUProjection)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
abbrev FramedPhase {base : Word} {s : State} (env : Environment base s)
    (fpcr : BitVec 32) (tick : Nat) (before : State) (events : List InstructionObservation) (after : State) :=
  FramedSchedule (imageAt base) env modelStep (modelEnvironment env) tick ⟨before, fpcr⟩ events ⟨after, fpcr⟩



inductive History {base : Word} (a : Call base) (env : Ambient a) : Trace → State → Prop where
  | start {before roots entry u}
      (first : FirstCall a.ready env.memory before entry)
      (root : RootsRun (start := entry) a.ready env.memory before.length roots u)
      (enter : FramedPhase env.memory env.fpcr 0 a.cpu before entry)
      (run : FramedPhase env.memory env.fpcr before.length entry roots u)
      : History a env (before ++ roots) u
  | wrap {es f u out} (prev : History a env es u) (edge : Step env.memory es.length u f out)
      (framed : FramedPhase env.memory env.fpcr es.length u f out)
      : History a env (es ++ f) out
  | transform {es f u out} (prev : History a env es u)
      (call : Launch a.ready env.memory u es.length env.fpcr) (run : call.Run f out)
      : History a env (es ++ f) out
  | reverse {es f u out} (prev : History a env es u) (turn : Turn base a.cpu u)
      (run : ReversalRun env.memory es.length u env.fpcr f out)
      : History a env (es ++ f) out
  | encode {es f u out} (prev : History a env es u)
      (sweep : Sweep a.ready env.memory env.fpcr 0 es.length u f out)
      : History a env (es ++ f) out
  | finish {es f u out} (prev : History a env es u) (exit : FinishRun (state := u) a.ready env.memory es.length f out)
      (framed : FramedPhase env.memory env.fpcr es.length u f out)
      : History a env (es ++ f) out

structure Checked {base : Word} (a : Call base) (env : Ambient a) (k : Nat)
    (es : Trace) (u : State) : Prop where
  path : History a env es u
  allowed : Allowed base a.cpu es
  bound : es.length ≤ k

variable {base : Word} {a : Call base} {env : Ambient a} {b : Call base} {other : Ambient b} {u out : State} {k : Nat} {es f : Trace}

theorem accesses_append (one : Allowed base a.cpu es) (two : Allowed base a.cpu f) :
    Allowed base a.cpu (es ++ f) := fun event h => (List.mem_append.mp h).elim (one event) (two event)

theorem Checked.add {j : Nat} (p : Checked a env k es u)
    (path : History a env (es ++ f) out) (access : Allowed base a.cpu f) (limit : f.length ≤ j)
     :
    Checked a env (k + j) (es ++ f) out :=
  ⟨path,accesses_append (a := a) p.allowed access,by rw [List.length_append];exact Nat.add_le_add p.bound limit⟩

theorem Checked.step (p : Checked a env k es u) (run : Step env.memory es.length u f out) {j : Nat} (len : f.length = j) :
    Checked a env (k + j) (es ++ f) out :=
  p.add (.wrap p.path run (lift_schedule run.path _)) run.access (le_of_eq len)

theorem Checked.end_loop (p : Checked a env k es u)
    (run : Sweep a.ready env.memory env.fpcr 0 es.length u f out) :
    Checked a env (k + 8192 * iterationBound) (es ++ f) out :=
  p.add (.encode p.path run) run.check.1 run.check.2

theorem Checked.finish (p : Checked a env k es u) (loop : Loop base a.cpu u 8192)
    (exit : FinishRun (state := u) a.ready env.memory es.length f out) :
    Checked a env (k + finishBound) (es ++ f) out ∧ Result base a.cpu out := by
  obtain ⟨value,bound⟩ := exit.complete loop
  exact ⟨p.add (.finish p.path exit (lift_schedule exit.scheduled _)) exit.safe bound,value⟩

end Crypto.Kzg.ExtendedCells.ARM64
