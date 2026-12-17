import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Verdict
import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedCallerEntry

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word writeWords_outside)
open Arm64 (Memory)

def Same (m n : Memory) (r : Region) := ∀ p, r.Contains p → n.cells p = m.cells p

variable {m n u : Memory} {r : Region} {q : Request} {b : Buffers}

theorem Same.trans (a : Same m n r) (c : Same n u r) : Same m u r :=
  fun p hit => (c p hit).trans (a p hit)

theorem Same.byte (h : Same m n r) (valid : r.Valid) (i : Nat) (fits : i < r.bytes) :
    n.read8 (r.base + BitVec.ofNat 64 i) = m.read8 (r.base + BitVec.ofNat 64 i) := by
  unfold Memory.read8
  rw [h _ (caller_region_contains_offset r valid _ fits)]

theorem Same.word (h : Same m n r) (valid : r.Valid) (i : Nat) (fits : i + 8 ≤ r.bytes) :
    n.read64 (r.base + BitVec.ofNat 64 i) = m.read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro k
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h _ (caller_region_contains_offset r valid _ (by omega))

theorem Same.first (h : Same m n r) (valid : r.Valid) (fits : 8 ≤ r.bytes) :
    n.read64 r.base = m.read64 r.base := by
  simpa using h.word valid 0 fits

theorem Same.item {l : ListBuffer} {w count i : Nat} (h : Same m n l.region)
    (v : l.Valid w count) (idx : i < count) : Same m n (l.item w i) :=
  fun p hit => h p (v.item_inside idx p hit)

theorem ListBuffer.Header.transport {l : ListBuffer} {w count : Nat}
    (a : l.Header m.read64 count) (v : l.Valid w count) (h : Same m n l.region) :
    l.Header n.read64 count := by
  have size : 24 ≤ l.region.bytes := by have := v.room; have := v.header; omega
  exact ⟨(h.first v.extent (by omega)).trans a.1,(h.word v.extent 8 (by omega)).trans a.2.1,
    (h.word v.extent 16 (by omega)).trans a.2.2⟩

namespace Buffers

def InputsKept (b : Buffers) (m n : Memory) := ∀ r ∈ b.shared, Same m n r

theorem Payload.transport (p : b.Payload q m) (v : b.Valid q) (h : b.InputsKept m n) :
    b.Payload q n := by
  constructor
  · intro i j
    exact (((h b.commitments.region (by simp [shared])).item v.commitments i.isLt).byte
      (v.commitments.validItem i.isLt) j.val j.isLt).trans (p.commitment i j)
  · intro i
    exact (((h b.commitmentIndices.region (by simp [shared])).item v.commitmentIndices i.isLt).first
      (v.commitmentIndices.validItem i.isLt) (by exact Nat.le_refl _)).trans (p.commitmentIndex i)
  · intro i
    exact (((h b.cellIndices.region (by simp [shared])).item v.cellIndices i.isLt).first
      (v.cellIndices.validItem i.isLt) (by exact Nat.le_refl _)).trans (p.cellIndex i)
  · intro i j
    exact (((h b.cells.region (by simp [shared])).item v.cells i.isLt).byte
      (v.cells.validItem i.isLt) j.val j.isLt).trans (p.cell i j)
  · intro i j
    exact (((h b.proofs.region (by simp [shared])).item v.proofs i.isLt).byte
      (v.proofs.validItem i.isLt) j.val j.isLt).trans (p.proof i j)

theorem Headers.transport (a : b.Headers q m) (v : b.Valid q) (h : b.InputsKept m n)
    (capacity : Same m n b.scratch) : b.Headers q n := by
  refine ⟨a.commitments.transport v.commitments (h _ (by simp [shared])),
    a.commitmentIndices.transport v.commitmentIndices (h _ (by simp [shared])),
    a.cellIndices.transport v.cellIndices (h _ (by simp [shared])),
    a.cells.transport v.cells (h _ (by simp [shared])),
    a.proofs.transport v.proofs (h _ (by simp [shared])),?_⟩
  rw [capacity.first v.scratch v.header,a.capacity]

theorem Prepared.transport (a : b.Prepared q m) (v : b.Ready q)
    (header : Same m n b.request) (table : Same m n (b.table q.m)) : b.Prepared q n := by
  constructor
  · intro i
    exact (header.word (v.inside _ (by simp)).1 (8 * i.val) (by change _ ≤ 56;omega)).trans (a.header i)
  · intro i
    exact (table.word (v.inside _ (by simp)).1 (8 * i.val) (by change _ ≤ 8 * q.m;omega)).trans (a.pointers i)

end Buffers

theorem stored (m : Memory) (p v : Address) : (m.write64 p v).read64 p = v := by
  simpa [writeWords] using writeWords_word m p (fun _ => v) 1 0 (by decide) (by decide)

theorem write_away (m : Memory) (p v : Address) (w : (⟨p,8⟩ : Region).Valid)
    (sep : (⟨p,8⟩ : Region).Disjoint r) : Same m (m.write64 p v) r := by
  intro x hx
  have away := Crypto.ARM64.Imported.caller_outside_delta ⟨p,8⟩ w x (fun hit => sep x ⟨hit,hx⟩)
  simpa [writeWords] using writeWords_outside m p (fun _ => v) 1 x away

#print axioms Buffers.Payload.transport
#print axioms Buffers.Prepared.transport
#print axioms write_away
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
