import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.DigestStorage
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestWide
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.RISCV64.Image}
namespace DigestArgs.Sent
variable {a : Sent r entries tick x y v} {m : DigestImage r image}
    {k : Nat} (h : a.Wide m k es z)

theorem storage (a : Sent r entries tick x y v) (m : DigestImage r image)
    (p : Address) (hit : (a.ready m).scope.exclusive p) :
    b.scratch.Contains p ∨ (Crypto.Kzg.CellChallenge.RISCV64.frame y.cpu).Contains p := by
  rw [HashEntry.guard_scope] at hit
  exact (a.admitted m).data.storage hit

include h
theorem Wide.cells (p : Address) (hit : (ownership b (stack r.start) fixed).protected p)
    (away : ¬(a.ready m).scope.exclusive p) :
    z.cpu.mem.cells p = y.cpu.mem.cells p :=
  h.result.keeps p hit away

theorem Wide.carried : Carried b (stack r.start) fixed y.cpu z.cpu := by
  constructor
  · intro p shared
    exact h.cells p (.inl shared) (fun own =>
      r.entry.regions.apart p shared ((a.delegate m).exclusive p own))
  · intro old
    exact ⟨fun p hit => h.result.readable p hit (old.read p hit),
      fun p hit => h.result.writable p hit (old.write p hit)⟩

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
    · exact a.launch.frame.separate 592 (by decide) p ⟨stackHit,hit⟩
  · intro p hit
    apply h.cells p (.inr (.inr (.inr hit)))
    intro own
    rcases a.storage m p own with scratch|stackHit
    · exact r.entry.regions.separate p ⟨scratch,hit⟩
    · exact r.entry.regions.stackOutput p ⟨a.launch.frame.inside 592 (by decide) p stackHit,hit⟩

theorem Wide.active : Active r z := by
  exact ⟨⟨a.incoming.carried.trans h.carried,a.incoming.board.of_system h.result.system,h.result.state⟩,
    h.result.value.sp.trans a.launch.frame.level⟩

#print axioms Wide.saved
#print axioms Wide.active
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
