import Proofs.KzgFk20.ARMExtendInvoke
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


variable {base : Word} {a : Call base} {env : Ambient a} {b : Call base} {other : Ambient b} {u out : State} {k : Nat} {es f : Trace}

set_option maxHeartbeats 5000000 in
theorem fk_entries (leftEnv : Ambient a) (rightEnv : Ambient b)
    (shared : PublicCall a b) :
    ∃ es u v, (Checked a leftEnv (startBound + Crypto.Kzg.RootsOfUnity.Qualified.ARM64.stepBound 8192) es u ∧ Prepared base a.cpu u) ∧
      (Checked b rightEnv (startBound + Crypto.Kzg.RootsOfUnity.Qualified.ARM64.stepBound 8192) es v ∧ Prepared base b.cpu v) := by
  obtain ⟨u,before,first⟩ := a.ready.first_call leftEnv.memory
  obtain ⟨v,prior,second⟩ := b.ready.first_call rightEnv.memory
  have equalBefore := first.trace.trans (shared.begin.trans second.trace.symm)
  subst prior
  obtain ⟨p,roots,r⟩ := a.ready.run_roots leftEnv.memory before.length first.cpu first.cells
  obtain ⟨q,events,t⟩ := b.ready.run_roots rightEnv.memory before.length second.cpu second.cells
  have same := paired_roots_trace r t shared.stack shared.roots
  subst events
  exact ⟨_,_,_,start_checked first r r.bound,start_checked second t t.bound⟩

#print axioms fk_entries
end Crypto.Kzg.ExtendedCells.ARM64
