import Proofs.KzgExtendedCells.X86Entrance
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read abiPlatform)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack framed_pc)
open Crypto.X86_64 (byteView_write64)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.X86_64 (Event)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.X86_64 (ReportedAccess)

variable {profile : Profile} {base : Val} {a : Call profile base} {env : Environment a.ready} {b : Call profile base} {other : Environment b.ready} {u out : Cpu} {k : Nat} {es f : Trace}

theorem fft_pair {v : Cpu} (shared : PublicCall a b)
    (p : Checked a env k es u) (q : Checked b other k es v)
    (left : Prepared profile base a.cpu u) (right : Prepared profile base b.cpu v) :
    ∃ events x y, Checked a env (k + 5 + Fft.X86_64.instructionBound 13) events x ∧
      Checked b other (k + 5 + Fft.X86_64.instructionBound 13) events y ∧
      AfterFft profile base a.cpu x ∧ AfterFft profile base b.cpu y := by
  obtain ⟨entryA,enterA,startA⟩ := Prepared.dispatch a.ready env es.length a.image left
  obtain ⟨entryB,enterB,startB⟩ := Prepared.dispatch b.ready other es.length b.image right
  have equalTrace : fftTrace profile base (a.cpu.regs.get .rsp - 56#64) = fftTrace profile base (b.cpu.regs.get .rsp - 56#64) := by simp only [shared.stack]
  rw [←equalTrace] at enterB
  have pathA := p.step enterA (j := 5) rfl
  have pathB := q.step enterB (j := 5) rfl
  let tick := (es ++ fftTrace profile base (a.cpu.regs.get .rsp - 56#64)).length
  let l : Launch a.ready env entryA tick :=
    ⟨startA.h,a.image⟩
  let r : Launch b.ready other entryB tick :=
    ⟨startB.h,b.image⟩
  have frame : fftFrame a.cpu = fftFrame b.cpu := by simp only [fftFrame,childStack,shared.stack]
  have req : args profile base a.cpu = args profile base b.cpu := by simp only [args,shared.destination,shared.roots]
  obtain ⟨x,y,obs,ra,rb,cost⟩ := l.pair r frame req
  exact ⟨_,x,y,pathA.add (.transform pathA.path l ra) ra.access cost,
    pathB.add (.transform pathB.path r rb) rb.access cost,l.pass ra startA,r.pass rb startB⟩

end Crypto.Kzg.ExtendedCells.X86_64
