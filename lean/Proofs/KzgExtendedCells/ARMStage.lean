import Proofs.KzgExtendedCells.ARMEntrance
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

theorem fft_pair {v : State} (shared : PublicCall a b)
    (p : Checked a env k es u) (q : Checked b other k es v)
    (left : Prepared base a.cpu u) (right : Prepared base b.cpu v) :
    ∃ events x y, Checked a env (k + 5 + Fft.ARM64.instructionBound 13) events x ∧
      Checked b other (k + 5 + Fft.ARM64.instructionBound 13) events y ∧
      AfterFft base a.cpu x ∧ AfterFft base b.cpu y := by
  obtain ⟨entryA,enterA,startA⟩ := Prepared.dispatch a.ready env.memory es.length left
  obtain ⟨entryB,enterB,startB⟩ := Prepared.dispatch b.ready other.memory es.length right
  have equalTrace : fftTrace base (localStack a.cpu) = fftTrace base (localStack b.cpu) := by simp only [localStack,shared.stack]
  rw [←equalTrace] at enterB
  have pathA := p.step enterA (j := 5) rfl
  have pathB := q.step enterB (j := 5) rfl
  let tick := (es ++ fftTrace base (localStack a.cpu)).length
  let l : Launch a.ready env.memory entryA tick env.fpcr :=
    ⟨startA.h,a.image⟩
  let r : Launch b.ready other.memory entryB tick other.fpcr :=
    ⟨startB.h,b.image⟩
  have frame : fftFrame a.cpu = fftFrame b.cpu := by simp only [fftFrame,localStack,shared.stack]
  have req : args base a.cpu = args base b.cpu := by simp only [args,shared.destination,shared.roots]
  obtain ⟨x,y,obs,ra,rb,cost⟩ := l.pair r frame req
  exact ⟨_,x,y,pathA.add (.transform pathA.path l ra) ra.access cost,
    pathB.add (.transform pathB.path r rb) rb.access cost,l.pass ra startA,r.pass rb startB⟩

end Crypto.Kzg.ExtendedCells.ARM64
