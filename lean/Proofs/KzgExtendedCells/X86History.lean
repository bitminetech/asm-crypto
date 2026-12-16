import Proofs.KzgExtendedCells.X86Result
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

inductive History {profile : Profile} {base : Val} (a : Call profile base) (env : Environment a.ready) : Trace → Cpu → Prop where
  | start {before roots mem u}
      (first : FirstCall a.ready env before mem)
      (root : RootsRun a.ready env before.length mem roots u)
      : History a env (before ++ roots) u
  | wrap {es f u out} (prev : History a env es u) (edge : Step (c := a.ready) env es.length u f out)
      : History a env (es ++ f) out
  | transform {es f u out} (prev : History a env es u)
      (call : Launch a.ready env u es.length) (run : call.Run f out)
      : History a env (es ++ f) out
  | reverse {es f u out} (prev : History a env es u) (turn : Turn profile base a.cpu u)
      (run : ReversalRun a.ready (turn.ready a.ready) env es.length f out)
      : History a env (es ++ f) out
  | encode {es f u out} (prev : History a env es u)
      (sweep : Sweep a.ready env 0 es.length u f out)
      : History a env (es ++ f) out
  | finish {es f u out} (prev : History a env es u) (exit : FinishRun (reversed := u) a.ready env es.length f out)
      : History a env (es ++ f) out

structure Checked {profile : Profile} {base : Val} (a : Call profile base) (env : Environment a.ready) (k : Nat)
    (es : Trace) (u : Cpu) : Prop where
  path : History a env es u
  allowed : Allowed profile base a.cpu es
  bound : es.length ≤ k

variable {profile : Profile} {base : Val} {a : Call profile base} {env : Environment a.ready} {b : Call profile base} {other : Environment b.ready} {u out : Cpu} {k : Nat} {es f : Trace}

theorem accesses_append (one : Allowed profile base a.cpu es) (two : Allowed profile base a.cpu f) :
    Allowed profile base a.cpu (es ++ f) := fun event h => (List.mem_append.mp h).elim (one event) (two event)

theorem Checked.add {j : Nat} (p : Checked a env k es u)
    (path : History a env (es ++ f) out) (access : Allowed profile base a.cpu f) (limit : f.length ≤ j)
     :
    Checked a env (k + j) (es ++ f) out :=
  ⟨path,accesses_append (a := a) p.allowed access,by rw [List.length_append];exact Nat.add_le_add p.bound limit⟩

theorem Checked.step (p : Checked a env k es u) (run : Step (c := a.ready) env es.length u f out) {j : Nat} (len : f.length = j) :
    Checked a env (k + j) (es ++ f) out :=
  p.add (.wrap p.path run) run.access (le_of_eq len)

theorem Checked.end_loop (p : Checked a env k es u)
    (run : Sweep a.ready env 0 es.length u f out) :
    Checked a env (k + 8192 * iterationBound) (es ++ f) out :=
  p.add (.encode p.path run) run.check.1 run.check.2

theorem Checked.finish (p : Checked a env k es u) (loop : Loop profile base a.cpu u 8192)
    (exit : FinishRun (reversed := u) a.ready env es.length f out) :
    Checked a env (k + finishBound) (es ++ f) out ∧ Result profile base a.cpu out := by
  obtain ⟨value,bound⟩ := exit.complete loop
  exact ⟨p.add (.finish p.path exit) exit.accesses bound,value⟩

end Crypto.Kzg.ExtendedCells.X86_64
