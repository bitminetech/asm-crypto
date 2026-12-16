import Proofs.KzgExtendedCells.RISCVResult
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

inductive History {base : Addr} (a : Call base) (env : Environment base a.cpu) : Trace → Machine → CPU → Prop where
  | start {before roots m entry n u}
      (first : FirstCall a.ready env before m entry)
      (root : RootsRun a.ready env before m entry roots n u)
      : History a env (before ++ roots) n u
  | wrap {es f m n u out} (prev : History a env es m u) (edge : Step env es.length m u f n out)
      : History a env (es ++ f) n out
  | transform {es f m n u out} (prev : History a env es m u)
      (call : Launch a.ready env u es.length m) (run : call.Run f out)
      (sail : Fft.RISCV64.SailRun u.pc env.schedule es.length m u f n out)
      (retire : Crypto.BlsClearCofactor.RISCV64.Retirement env.schedule es.length m u f n out)
      : History a env (es ++ f) n out
  | reverse {es f m n u out} (prev : History a env es m u) (turn : Turn base a.cpu u)
      (run : ReversalRun a.ready env es.length m turn f n out)
      : History a env (es ++ f) n out
  | encode {es f m n u out} (prev : History a env es m u)
      (sweep : Sweep a.ready env 0 es.length m u f n out)
      : History a env (es ++ f) n out
  | finish {es f m n u out} (prev : History a env es m u) (exit : FinishRun (s := a.cpu) (env := env) (start := es.length) (mBit := m) (reversed := u) f n out)
      : History a env (es ++ f) n out

structure Checked {base : Addr} (a : Call base) (env : Environment base a.cpu) (k : Nat)
    (es : Trace) (m : Machine) (u : CPU) : Prop where
  path : History a env es m u
  allowed : Allowed base a.cpu es
  bound : es.length ≤ k
  state : StateAgrees m u
  system : SystemRegistersAgree env.machine m

variable {base : Addr} {a : Call base} {env : Environment base a.cpu} {b : Call base} {other : Environment base b.cpu} {u out : CPU} {k : Nat} {es f : Trace} {m n : Machine}

theorem accesses_append (one : Allowed base a.cpu es) (two : Allowed base a.cpu f) :
    Allowed base a.cpu (es ++ f) := fun event h => (List.mem_append.mp h).elim (one event) (two event)

theorem Checked.add {j : Nat} (p : Checked a env k es m u)
    (path : History a env (es ++ f) n out) (access : Allowed base a.cpu f) (limit : f.length ≤ j)
    (alive : StateAgrees n out) (system : SystemRegistersAgree m n) :
    Checked a env (k + j) (es ++ f) n out :=
  ⟨path,accesses_append (a := a) p.allowed access,by rw [List.length_append];exact Nat.add_le_add p.bound limit,alive,p.system.trans system⟩

theorem Checked.step (p : Checked a env k es m u) (run : Step env es.length m u f n out) {j : Nat} (len : f.length = j) :
    Checked a env (k + j) (es ++ f) n out :=
  p.add (.wrap p.path run) run.access (le_of_eq len) run.state run.system

theorem Checked.end_loop (p : Checked a env k es m u)
    (run : Sweep a.ready env 0 es.length m u f n out) :
    Checked a env (k + 8192 * iterationBound) (es ++ f) n out :=
  p.add (.encode p.path run) run.check.1 run.check.2.1 (run.alive p.state) run.check.2.2

theorem Checked.finish (p : Checked a env k es m u) (loop : Loop base a.cpu u 8192)
    (exit : FinishRun (s := a.cpu) (env := env) (start := es.length) (mBit := m) (reversed := u) f n out) :
    Checked a env (k + finishBound) (es ++ f) n out ∧ Result base a.cpu out := by
  obtain ⟨value,bound⟩ := exit.complete loop a.ready
  exact ⟨p.add (.finish p.path exit) exit.accesses bound exit.alive exit.system,value⟩

end Crypto.Kzg.ExtendedCells.RISCV64
