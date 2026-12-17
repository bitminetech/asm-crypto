import Proofs.KzgComputeCellsAndKzgProofs.RISCVPaired
import Proofs.HMACSHA256.BorrowedNative
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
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
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Addr) where
  cpu : CPU
  size : Nat
  rom : Region → Prop
  setup : EthLib.Cryptography.Kzg.TrustedSetup
  ready : Invocation rom base cpu size
  library : Library ready setup

def PublicCall {base : Addr} (a b : Call base) :=
  a.size = b.size ∧ a.rom = b.rom ∧ retained a.ready = retained b.ready ∧ Public a.cpu b.cpu a.size

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := fun {base} c => Environment c.rom base c.cpu c.size
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope c.rom base c.cpu c.size
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {_} c => Result c.setup c.ready
  stepBound _ := stepBound
  scheduled := fun {_} c env trace out => Execution c.ready env trace out
  costed := fun {_} c env profile trace out cost => Execution c.ready env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_compute_cells_and_kzg_proofs

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace,out,done⟩ := complete call.ready call.library env
    refine ⟨out,trace,done.path,done.bound,done.result,fun e he a ha => ?_⟩
    obtain ⟨access,present,rfl⟩ := List.mem_map.mp ha
    exact done.allowed e he access present
  · intro base a b envA envB shared cost
    change PublicCall a b at shared
    cases a with
    | mk s size rom st c first =>
      cases b with
      | mk t n rom₂ st₂ d second =>
        obtain ⟨eq,rs,image,same⟩ := shared
        change rom = rom₂ at rs
        subst rom₂
        change size = n at eq
        subst n
        obtain ⟨_,trace,x,y,west,east⟩ :=
          paired c d first second image envA envB same
        exact ⟨x,y,trace,(trace.map cost).sum,⟨west.path,rfl⟩,⟨east.path,rfl⟩⟩

#print axioms equal
end kzg_compute_cells_and_kzg_proofs

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
