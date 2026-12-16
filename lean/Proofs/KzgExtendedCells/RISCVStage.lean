import Proofs.KzgExtendedCells.RISCVEntrance
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Reg reg_put Access memoryEvent)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.RISCV64 (memoryEvent)

variable {base : Addr} {a : Call base} {env : Environment base a.cpu} {b : Call base} {other : Environment base b.cpu} {u out : CPU} {k : Nat} {es f : Trace} {m n : Machine}

theorem fft_pair {v : CPU} (shared : PublicCall a b)
    (p : Checked a env k es m u) (q : Checked b other k es n v)
    (left : Prepared base a.cpu u) (right : Prepared base b.cpu v) :
    ∃ events j l x y, Checked a env (k + 7 + Fft.RISCV64.instructionBound 13) events j x ∧
      Checked b other (k + 7 + Fft.RISCV64.instructionBound 13) events l y ∧
      AfterFft base a.cpu x ∧ AfterFft base b.cpu y := by
  obtain ⟨mA,entryA,enterA,startA⟩ := Prepared.dispatch a.ready env es.length (env.board.of_system p.system) p.state left
  obtain ⟨mB,entryB,enterB,startB⟩ := Prepared.dispatch b.ready other es.length (other.board.of_system q.system) q.state right
  have pathA := p.step enterA (j := 7) rfl
  have pathB := q.step enterB (j := 7) rfl
  let tick := (es ++ fftTrace base).length
  let l : Launch a.ready env entryA tick mA :=
    ⟨startA.h,a.image,env.board.of_system pathA.system,pathA.state⟩
  let r : Launch b.ready other entryB tick mB :=
    ⟨startB.h,b.image,other.board.of_system pathB.system,pathB.state⟩
  have frame : fftFrame a.cpu = fftFrame b.cpu := by simp only [fftFrame,shared.stack]
  have req : args base a.cpu = args base b.cpu := by simp only [args,shared.destination,shared.roots]
  obtain ⟨x,y,obs,ra,rb,cost⟩ := l.pair r frame req
  obtain ⟨j,sa,ta,stA,syA,doneA⟩ := l.pass ra startA
  obtain ⟨z,sb,tb,stB,syB,doneB⟩ := r.pass rb startB
  exact ⟨_,j,z,x,y,pathA.add (.transform pathA.path l ra sa ta) ra.access cost stA syA,
    pathB.add (.transform pathB.path r rb sb tb) rb.access cost stB syB,doneA,doneB⟩

end Crypto.Kzg.ExtendedCells.RISCV64
