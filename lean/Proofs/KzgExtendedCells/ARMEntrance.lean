import Proofs.KzgExtendedCells.ARMHistory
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


def startBound := (enterTrace 0 0).length + 8 * 16384 + 4

theorem root_count (base : Word) (s : State) : (rootTrace base s).length = startBound := by
  rw [rootTrace,frontTrace,List.length_append,List.length_append,pad_length]
  rfl

variable {base : Word} {a : Call base} {env : Ambient a} {b : Call base} {other : Ambient b} {u out : State} {k : Nat} {es f : Trace}

theorem PublicCall.begin (shared : PublicCall a b) : rootTrace base a.cpu = rootTrace base b.cpu := by
  simp only [rootTrace,frontTrace,coeff,poly,localStack,shared.stack,shared.input,shared.destination]

theorem start_checked {before roots : Trace} {entry : State}
      (first : FirstCall a.ready env.memory before entry)
      (root : RootsRun (start := entry) a.ready env.memory before.length roots u)
      (limit : roots.length ≤ k) :
    Checked a env (startBound+k) (before ++ roots) u ∧ Prepared base a.cpu u := by
  refine ⟨⟨.start first root (lift_schedule first.scheduled _) (lift_schedule root.scheduled _),
    accesses_append (a := a) first.accesses ?_,?_⟩,root.prepared first⟩
  · exact fun e hit => widen_access a.ready.rootShare a.ready.rootUse (root.accesses e hit)
  · rw [List.length_append,first.trace,root_count]
    exact Nat.add_le_add_left limit _

theorem entry (a : Call base) (env : Ambient a) :
    ∃ es u, Checked a env (startBound + Crypto.Kzg.RootsOfUnity.Qualified.ARM64.stepBound 8192) es u ∧
      Prepared base a.cpu u := by
  obtain ⟨entry,before,first⟩ := a.ready.first_call env.memory
  obtain ⟨u,roots,root⟩ := a.ready.run_roots env.memory before.length first.cpu first.cells
  exact ⟨_,_,start_checked first root root.bound⟩

set_option maxHeartbeats 5000000 in
theorem entries (leftEnv : Ambient a) (rightEnv : Ambient b)
    (shared : PublicCall a b) :
    ∃ k es u v, (Checked a leftEnv k es u ∧ Prepared base a.cpu u) ∧
      (Checked b rightEnv k es v ∧ Prepared base b.cpu v) := by
  obtain ⟨u,before,first⟩ := a.ready.first_call leftEnv.memory
  obtain ⟨v,prior,second⟩ := b.ready.first_call rightEnv.memory
  have equalBefore := first.trace.trans (shared.begin.trans second.trace.symm)
  subst prior
  obtain ⟨p,roots,r⟩ := a.ready.run_roots leftEnv.memory before.length first.cpu first.cells
  obtain ⟨q,events,t⟩ := b.ready.run_roots rightEnv.memory before.length second.cpu second.cells
  have same := paired_roots_trace r t shared.stack shared.roots
  subst events
  exact ⟨_,_,_,_,start_checked first r r.bound,start_checked second t t.bound⟩

end Crypto.Kzg.ExtendedCells.ARM64
