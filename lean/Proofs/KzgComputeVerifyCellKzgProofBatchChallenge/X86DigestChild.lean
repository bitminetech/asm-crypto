import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestImage
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.X86_64.Image}

open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.ComputeChallenge.X86_64 (nested)
namespace DigestArgs.Sent
variable (a : Sent r entries tick x y v) (m : DigestImage r image)
variable (df : x.cpu.flags.df = false)

theorem delegate :
    Delegated (ownership b (stack r.start) fixed) (a.ready m df).scope := by
  rw [HashEntry.guard_scope]
  exact (a.admitted df m).grants (a.nested_frame m)

noncomputable def child (k : Nat) : (a.ready m df).Environment :=
  nested r.env k (a.delegate m df)

theorem paired {kb : Nat} (other : Sent d entries kb z t w) (ri : DigestImage d image)
    (level : r.top = d.top) (dg : z.cpu.flags.df = false) (la lb : Nat) :
    ∃ es u o, HashEntry.Run (a.ready m df) (a.child m df la) es u ∧
      HashEntry.Run (other.ready ri dg) (other.child ri dg lb) es o := by
  have eq : r.start.regs.get .rsp = d.start.regs.get .rsp := by unfold Runtime.top at level;bv_omega
  have level' : y.cpu.regs.get .rsp = t.cpu.regs.get .rsp := by rw [a.launch.frame.level,other.launch.frame.level,eq]
  have same := (a.admitted df m).same (other.admitted dg ri) level'
    (a.launch.link.trans other.launch.link.symm)
  apply HashEntry.scheduled_pair
  exact ⟨same.result,same.request,same.scratch,same.extent,same.stack,same.link,
    same.commitments,same.entries,same.table,same.commitmentIndices,same.cellIndices,same.cells,
    same.proofs,same.pointers⟩

#print axioms delegate
#print axioms paired
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
