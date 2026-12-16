import Proofs.KzgComputeCells.ARMPaired
import Proofs.HMACSHA256.BorrowedNative
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ComputeCells.ARM64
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
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (observedAccessEvent)

structure Call (base : Word) where
  cpu : State
  size : Nat
  ready : Invocation base cpu size

def PublicCall {base : Word} (a b : Call base) :=
  a.size = b.size ∧ Public a.cpu b.cpu a.size

structure Ambient {base : Word} (a : Call base) where
  memory : Environment base a.cpu a.size
  fpcr : BitVec 32

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Ambient
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu c.size
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.memory.event
  permittedEnvironment env tick state := env.memory.accesses tick state trivial
  result := fun {_} c => Result c.ready
  stepBound _ := stepBound
  scheduled := fun {_} c env trace out => Execution c.ready env.memory env.fpcr trace out
  costed := fun {_} c env profile trace out cost => Execution c.ready env.memory env.fpcr trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_compute_cells

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace,out,done⟩ := complete call.ready env.memory env.fpcr
    exact ⟨out,trace,done.path,done.bound,done.result,fun e he a ha =>
      (List.mem_singleton.mp ha).symm ▸ done.allowed e he⟩
  · intro base a b envA envB shared cost
    change PublicCall a b at shared
    cases a with
    | mk s size c =>
      cases b with
      | mk t n d =>
        obtain ⟨eq,same⟩ := shared
        change size = n at eq
        subst n
        obtain ⟨_,trace,x,y,west,east⟩ :=
          paired c d envA.memory envB.memory envA.fpcr envB.fpcr same
        exact ⟨x,y,trace,(trace.map cost).sum,⟨west.path,rfl⟩,⟨east.path,rfl⟩⟩

#print axioms equal
end kzg_compute_cells

end Crypto.Kzg.ComputeCells.ARM64
