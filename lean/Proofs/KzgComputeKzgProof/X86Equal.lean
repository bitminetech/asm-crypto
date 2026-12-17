import Proofs.KzgComputeKzgProof.X86Paired
import Proofs.HMACSHA256.BorrowedNative
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ComputeKzgProof.X86_64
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
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (profile : Profile) (base : Val) where
  cpu : Cpu
  size : Nat
  rom : Region → Prop
  st : EthLib.Cryptography.Kzg.TrustedSetup
  ready : Invocation rom profile base cpu size
  conditions : Conditions ready st

def PublicCall {profile : Profile} {base : Val} (a b : Call profile base) :=
  a.size = b.size ∧ a.rom = b.rom ∧ Public a.cpu b.cpu a.size

noncomputable def specification (profile : Profile) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call profile
  Environment := fun {_} c => Environment c.ready
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope c.rom profile base c.cpu c.size
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {_} c => Result c.ready c.st
  stepBound call := stepBound call.ready
  scheduled := fun {_} c env trace out => Execution c.ready env trace out
  costed := fun {_} c env profile trace out cost => Execution c.ready env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_compute_kzg_proof

noncomputable def requirements (profile : Profile) : Stateless.Requirements := (specification profile).requirements

theorem equal (profile : Profile) : Stateless.Equal (requirements profile) := by
  refine (specification profile).equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace,out,_,done,_⟩ := paired call.ready call.ready env env
      call.conditions call.conditions ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨out,trace,done.path,done.bound,done.result,fun e he a ha =>
      (List.mem_singleton.mp ha).symm ▸ done.allowed e he⟩
  · intro base a b envA envB shared cost
    change PublicCall a b at shared
    cases a with
    | mk s size rom st c one =>
      cases b with
      | mk t n other setup d two =>
        obtain ⟨eq,regions,same⟩ := shared
        change size = n at eq
        change rom = other at regions
        subst n
        subst other
        obtain ⟨trace,x,y,west,east⟩ :=
          paired c d envA envB one two same
        exact ⟨x,y,trace,(trace.map cost).sum,⟨west.path,rfl⟩,⟨east.path,rfl⟩⟩

#print axioms equal
end kzg_compute_kzg_proof

end Crypto.Kzg.ComputeKzgProof.X86_64
