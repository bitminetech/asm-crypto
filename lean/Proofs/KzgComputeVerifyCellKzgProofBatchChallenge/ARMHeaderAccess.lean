import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMGuardTrace
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)
open Crypto.HMACSHA256.ARM64 (decodedEvents restore_code_events savedRegister)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

open Crypto.ARM64.Imported (caller_region_read caller_region_write)


open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read8 restricted_read64 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp12Mul.ARM64 (view)

theorem AccessRights.clipped (h : AccessRights b stk fixed s) :
    AccessRights b stk fixed (view (ownership b stk fixed) s) :=
  ⟨fun p hit => restrict_byte_read hit (h.read p hit),
   fun p hit => restrict_byte_write hit (h.write p hit)⟩

theorem AccessRights.wordAt (h : AccessRights b stk fixed s) {r : Region}
    (valid : r.Valid) (held : ∀ p, r.Contains p → (ownership b stk fixed).protected p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    s.mem.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
  caller_region_read s.mem r valid (fun p hit => h.read p (held p hit)) off 8 fits

theorem AccessRights.store (h : AccessRights b stk fixed s) {r : Region}
    (valid : r.Valid) (held : ∀ p, r.Contains p → (ownership b stk fixed).exclusive p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    s.mem.canWrite (r.base + BitVec.ofNat 64 off) 8 = true :=
  caller_region_write s.mem r valid (fun p hit => h.write p (held p hit)) off 8 fits

theorem clipped_input {sc : Crypto.Baseline.BorrowScope} {m : Arm64.Memory}
    (h : b.Headers q m) (d : b.Payload q m) :
    b.Headers q (restrictMem sc m) ∧ b.Payload q (restrictMem sc m) := by
  have eq : (restrictMem sc m).read64 = m.read64 := funext (restricted_read64 sc m)
  refine ⟨?_,?_⟩
  · constructor <;> rw [eq]
    exact h.commitments
    exact h.commitmentIndices
    exact h.cellIndices
    exact h.cells
    exact h.proofs
    exact h.capacity
  · exact ⟨fun i j => (restricted_read8 _ _ _).trans (d.commitment i j),
      fun i => (restricted_read64 _ _ _).trans (d.commitmentIndex i),
      fun i => (restricted_read64 _ _ _).trans (d.cellIndex i),
      fun i j => (restricted_read8 _ _ _).trans (d.cell i j),
      fun i j => (restricted_read8 _ _ _).trans (d.proof i j)⟩

theorem AccessRights.header (h : AccessRights b stk fixed s)
    {l : ListBuffer} {w n : Nat} (v : l.Valid w n) (member : l.region ∈ b.shared)
    (off : Nat) (fits : off + 8 ≤ 24) :
    s.mem.canRead (l.region.base + BitVec.ofNat 64 off) 8 = true :=
  h.wordAt v.extent (fun _ hit => .inl (.inl ⟨_,member,hit⟩)) off
    (by have := v.room; have := v.header; omega)

theorem AccessRights.capacity (h : AccessRights b stk fixed s) (v : b.Valid q) :
    s.mem.canRead b.scratch.base 8 = true := by
  simpa using h.wordAt v.scratch (fun _ hit => .inr (.inr (.inl hit))) 0 v.header

theorem EntryData.clipped (a : EntryData s b q fixed) (h : AccessRights b (stack s) fixed s) :
    EntryData (view (ownership b (stack s) fixed) s) b q fixed := by
  obtain ⟨headers,data⟩ := clipped_input (sc := ownership b (stack s) fixed) a.headers a.payload
  refine ⟨a.regions,a.enough,a.aligned,headers,data,a.commitments,a.commitmentIndices,
    a.cellIndices,a.cells,a.proofs,a.dest,a.result,⟨a.save.aligned,a.save.saveAligned,?_⟩,?_,?_,?_,?_⟩

  · exact fun i => h.clipped.store a.spill_valid (fun p hit => .inl (a.spill_inside p hit))
      (8 * i.val) (by change _ ≤ 96;have := i.isLt;omega)
  · exact fun i => h.clipped.wordAt a.spill_valid (fun p hit => .inr (.inl (a.spill_inside p hit)))
      (8 * i.val) (by change _ ≤ 96;have := i.isLt;omega)
  · exact h.clipped.header a.regions.commitments (by simp [Buffers.shared]) 16 (by decide)
  · exact h.clipped.header a.regions.commitmentIndices (by simp [Buffers.shared]) 16 (by decide)
  · exact h.clipped.capacity a.regions.toValid

#print axioms EntryData.clipped

#print axioms AccessRights.header
#print axioms AccessRights.store
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
