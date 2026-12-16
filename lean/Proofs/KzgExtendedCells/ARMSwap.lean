import Proofs.KzgExtendedCells.ARMStage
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

theorem reverse_pair {v : State} (shared : PublicCall a b)
    (p : Checked a env k es u) (q : Checked b other k es v)
    (left : AfterFft base a.cpu u) (right : AfterFft base b.cpu v) :
    ∃ events x y, Checked a env (k + 4 + (Crypto.KzgBitReversal.ARM64.stepBound 13 32)) events x ∧
      Checked b other (k + 4 + (Crypto.KzgBitReversal.ARM64.stepBound 13 32)) events y ∧
      Transformed base a.cpu x ∧ Transformed base b.cpu y := by
  obtain ⟨entryA,enterA,startA⟩ := AfterFft.turn a.ready env.memory es.length left
  obtain ⟨entryB,enterB,startB⟩ := AfterFft.turn b.ready other.memory es.length right
  have equalTrace : reversalTrace base (localStack a.cpu) = reversalTrace base (localStack b.cpu) := by simp only [localStack,shared.stack]
  rw [←equalTrace] at enterB
  have pathA := p.step enterA (j := 4) rfl
  have pathB := q.step enterB (j := 4) rfl
  let tick := (es ++ reversalTrace base (localStack a.cpu)).length
  obtain ⟨x,f1,⟨ra⟩⟩ := startA.run_reversal a.ready env.memory tick env.fpcr
  obtain ⟨y,f2,⟨rb⟩⟩ := startB.run_reversal b.ready other.memory tick other.fpcr
  have eq : f1 = f2 := by
    rw [ra.observations,rb.observations]
    simp only [Crypto.KzgBitReversal.ARM64.physicalTrace,ra.admission.cpu,rb.admission.cpu,
      startA.pc,startB.pc,startA.dest,startB.dest,startA.order,startB.order,startA.stride,startB.stride,
      startA.stable.stack,startB.stable.stack,startA.link,startB.link,
      ra.admission.bits,ra.admission.stride,rb.admission.bits,rb.admission.stride,
      localStack,shared.stack,shared.destination]
  subst f2
  exact ⟨_,x,y,pathA.add (.reverse pathA.path startA ra) ra.safe ra.count,
    pathB.add (.reverse pathB.path startB rb) rb.safe rb.count,
    startA.transformed a.ready ra,startB.transformed b.ready rb⟩

end Crypto.Kzg.ExtendedCells.ARM64
