import Proofs.KzgExtendedCells.X86Stage
import Proofs.KzgDomain.Qualified.X86ReversePublic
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

open Crypto.KzgBitReversal.X86_64 (domain_call_trace callCode)
attribute [local irreducible] Crypto.KzgBitReversal.X86_64.callCode
private theorem reverse_observation {profile : Profile} {base : Val} {a b left right : Cpu}
    {c : Invocation profile base a} {d : Invocation profile base b} (west : ReversalReady profile base a left) (east : ReversalReady profile base b right)
    (stack : a.regs.get .rsp = b.regs.get .rsp) (dest : a.regs.get .rsi = b.regs.get .rsi) :
    Crypto.KzgBitReversal.X86_64.observations (callCode 13 32) left =
      Crypto.KzgBitReversal.X86_64.observations (callCode 13 32) right := by
  have sameSP := west.stack.trans ((congrArg (· - 64#64) stack).trans east.stack.symm)
  exact domain_call_trace (c.native_reversal west) (d.native_reversal east) rfl rfl
    (west.dest.trans (dest.trans east.dest.symm)) sameSP (west.length.trans east.length.symm)
    (west.stride.trans east.stride.symm)


variable {profile : Profile} {base : Val} {a : Call profile base} {env : Environment a.ready} {b : Call profile base} {other : Environment b.ready} {u out : Cpu} {k : Nat} {es f : Trace}

theorem reverse_pair {v : Cpu} (shared : PublicCall a b)
    (p : Checked a env k es u) (q : Checked b other k es v)
    (left : AfterFft profile base a.cpu u) (right : AfterFft profile base b.cpu v) :
    ∃ events x y, Checked a env (k + 4 + (Crypto.KzgBitReversal.X86_64.stepBound 13 32)) events x ∧
      Checked b other (k + 4 + (Crypto.KzgBitReversal.X86_64.stepBound 13 32)) events y ∧
      Transformed profile base a.cpu x ∧ Transformed profile base b.cpu y := by
  obtain ⟨entryA,enterA,startA⟩ := AfterFft.turn a.ready env es.length left
  obtain ⟨entryB,enterB,startB⟩ := AfterFft.turn b.ready other es.length right
  have equalTrace : reversalTrace profile base (a.cpu.regs.get .rsp - 56#64) = reversalTrace profile base (b.cpu.regs.get .rsp - 56#64) := by simp only [shared.stack]
  rw [←equalTrace] at enterB
  have pathA := p.step enterA (j := 4) rfl
  have pathB := q.step enterB (j := 4) rfl
  let tick := (es ++ reversalTrace profile base (a.cpu.regs.get .rsp - 56#64)).length
  obtain ⟨f1,x,ra⟩ := a.ready.run_reversal (startA.ready a.ready) env tick
  obtain ⟨f2,y,rb⟩ := b.ready.run_reversal (startB.ready b.ready) other tick
  obtain ⟨_,traceA⟩ := ra.traceNative
  obtain ⟨_,traceB⟩ := rb.traceNative
  have sameBit := traceA.observations_eq.trans
    ((reverse_observation (c := a.ready) (d := b.ready) (startA.ready a.ready) (startB.ready b.ready)
      shared.stack shared.destination).trans traceB.observations_eq.symm)
  subst f2
  refine ⟨_,x,y,pathA.add (.reverse pathA.path startA ra) ?_ ra.bound,
    pathB.add (.reverse pathB.path startB rb) ?_ rb.bound,
    startA.transformed a.ready ra,startB.transformed b.ready rb⟩
  · exact fun e h => include_access (a.ready.reversal_protected (startA.ready a.ready))
      (a.ready.reversal_use (startA.ready a.ready)) (ra.accesses e h)
  · exact fun e h => include_access (b.ready.reversal_protected (startB.ready b.ready))
      (b.ready.reversal_use (startB.ready b.ready)) (rb.accesses e h)

end Crypto.Kzg.ExtendedCells.X86_64
