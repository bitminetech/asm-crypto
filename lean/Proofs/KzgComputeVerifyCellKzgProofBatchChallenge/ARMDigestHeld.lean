import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.DigestStorage
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestWide
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.ARM64
open Crypto.Kzg.CellChallenge.ARM64.Qualified
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.ARM64.Image}
namespace DigestArgs.Sent
variable {a : Sent r entries tick x y v} {m : DigestImage r image} {fp : BitVec 32}
    {k : Nat} (h : a.Wide m fp k es z)

theorem storage (a : Sent r entries tick x y v) (m : DigestImage r image)
    (p : Address) (hit : (a.ready m).body.scope.exclusive p) :
    b.scratch.Contains p ∨ (Crypto.Kzg.CellChallenge.ARM64.frame y.cpu).Contains p := by
  rw [HashEntry.guard_scope] at hit
  exact (a.admitted m).data.storage hit

include h
theorem Wide.cells (p : Address) (hit : (ownership b (stack r.start) fixed).protected p)
    (away : ¬(a.ready m).body.scope.exclusive p) :
    z.cpu.mem.cells p = y.cpu.mem.cells p :=
  h.keeps p hit away

theorem Wide.carried : Carried b (stack r.start) fixed y.cpu z.cpu := by
  constructor
  · intro p shared
    exact h.cells p (.inl shared) (fun own =>
      r.entry.regions.apart p shared ((a.delegate m).exclusive p own))
  · intro old
    exact ⟨fun p hit => h.readable p hit (old.read p hit),
      fun p hit => h.writable p hit (old.write p hit)⟩

theorem Wide.saved :
    Same x.cpu.mem z.cpu.mem (spill r.start) ∧
    Same x.cpu.mem z.cpu.mem b.output := by
  refine ⟨a.held.spills.trans ?_,a.held.output.trans ?_⟩
  · intro p hit
    have inside := r.entry.spill_inside p hit
    apply h.cells p (.inr (.inl inside))
    intro own
    rcases a.storage m p own with scratch|stackHit
    · exact r.entry.regions.stackStorage p ⟨inside,scratch⟩
    · exact a.launch.frame.separate 512 (by decide) p ⟨stackHit,hit⟩
  · intro p hit
    apply h.cells p (.inr (.inr (.inr hit)))
    intro own
    rcases a.storage m p own with scratch|stackHit
    · exact r.entry.regions.separate p ⟨scratch,hit⟩
    · exact r.entry.regions.stackOutput p ⟨a.launch.frame.inside 512 (by decide) p stackHit,hit⟩

theorem Wide.active : Active r z := by
  exact ⟨⟨a.incoming.carried.trans h.carried,h.result.live⟩,
    h.result.abi.stack.trans a.launch.frame.level⟩

#print axioms Wide.saved
#print axioms Wide.active
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
