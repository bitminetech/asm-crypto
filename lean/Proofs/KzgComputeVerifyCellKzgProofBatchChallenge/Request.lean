import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Layout

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open Crypto.Baseline (Address Region)
open Crypto.Kzg.CellChallenge (Inputs Entry RequestLayout EncodedRequest encodeCell)
open EthLib.Cryptography.Kzg (CosetEvals)

namespace Buffers

structure Headers (b : Buffers) (q : Request) (mem : Arm64.Memory) : Prop where
  commitments : b.commitments.Header mem.read64 q.m
  commitmentIndices : b.commitmentIndices.Header mem.read64 q.n
  cellIndices : b.cellIndices.Header mem.read64 q.cellIndices.size
  cells : b.cells.Header mem.read64 q.cells.size
  proofs : b.proofs.Header mem.read64 q.proofs.size
  capacity : (mem.read64 b.scratch.base).toNat = b.scratch.bytes

/-- This describes raw caller bytes, before point and field validation. -/
structure Payload (b : Buffers) (q : Request) (mem : Arm64.Memory) : Prop where
  commitment : ∀ (i : Fin q.m) (j : Fin 48),
    mem.read8 ((b.commitments.item 48 i.val).base + BitVec.ofNat 64 j.val) =
      q.commitments[i.val][j.val].toBitVec
  commitmentIndex : ∀ i : Fin q.n,
    mem.read64 (b.commitmentIndices.item 8 i.val).base =
      BitVec.ofNat 64 q.commitmentIndices[i.val].toNat
  cellIndex : ∀ i : Fin q.cellIndices.size,
    mem.read64 (b.cellIndices.item 8 i.val).base =
      BitVec.ofNat 64 q.cellIndices[i.val].toNat
  cell : ∀ (i : Fin q.cells.size) (j : Fin 2048),
    mem.read8 ((b.cells.item 2048 i.val).base + BitVec.ofNat 64 j.val) =
      q.cells[i.val][j.val].toBitVec
  proof : ∀ (i : Fin q.proofs.size) (j : Fin 48),
    mem.read8 ((b.proofs.item 48 i.val).base + BitVec.ofNat 64 j.val) =
      q.proofs[i.val][j.val].toBitVec

def layout (b : Buffers) (m n : Nat) : RequestLayout m n where
  base := b.request.base
  table := (b.table m).base
  pointers := Vector.ofFn fun i => (b.commitments.item 48 i.val).base
  commitmentIndices := b.commitmentIndices.data
  cellIndices := b.cellIndices.data
  cells := b.cells.data
  proofs := b.proofs.data

structure Prepared (b : Buffers) (q : Request) (mem : Arm64.Memory) : Prop where
  header : ∀ i : Fin 7, mem.read64 (b.request.base + BitVec.ofNat 64 (8 * i.val)) =
    (b.layout q.m q.n).header[i.val]
  pointers : ∀ i : Fin q.m,
    mem.read64 ((b.table q.m).base + BitVec.ofNat 64 (8 * i.val)) =
      (b.commitments.item 48 i.val).base

private theorem projected {α β : Type} {xs : Array α} {ys : Array β} {f : α → β}
    (eq : xs.map f = ys) (i : Fin xs.size) :
    ∃ h : i.val < ys.size, (ys[i.val]'h) = f xs[i.val] := by
  subst ys
  exact ⟨by simp,Array.getElem_map ..⟩

theorem pointer (b : Buffers) (m n : Nat) (i : Fin m) :
    (b.layout m n).pointers[i] = (b.commitments.item 48 i.val).base := by
  change (b.layout m n).pointers[i.val] = _
  simp only [layout,Vector.getElem_ofFn]

theorem encoded {b : Buffers} {q : Request} {mem : Arm64.Memory}
    {vs : Array CosetEvals} {es : Array Entry}
    (raw : Payload b q mem) (prep : Prepared b q mem) (packed : Packed q vs es) :
    EncodedRequest mem ⟨q.commitments,es⟩ (b.layout q.m es.size) := by
  constructor
  · intro i
    change mem.read64 (b.request.base + BitVec.ofNat 64 (8 * i.val)) =
      (b.layout q.m es.size).header[i.val]
    rw [packed.size]
    exact prep.header i
  · intro i
    rw [pointer]
    exact prep.pointers i
  · intro i j
    rw [pointer]
    exact raw.commitment i j
  · intro i
    obtain ⟨h,e⟩ := projected packed.commits i
    have read := raw.commitmentIndex ⟨i.val,h⟩
    simpa only [e, ListBuffer.item, layout, BitVec.ofNat_add, BitVec.add_assoc] using read
  · intro i
    obtain ⟨h,e⟩ := projected packed.indices i
    have read := raw.cellIndex ⟨i.val,h⟩
    simpa only [e, ListBuffer.item, layout, BitVec.ofNat_add, BitVec.add_assoc] using read
  · intro i j
    obtain ⟨h,e⟩ := projected packed.cells i
    have read := raw.cell ⟨i.val,h⟩ j
    simpa only [e, ListBuffer.item, layout, BitVec.ofNat_add, BitVec.add_assoc] using read
  · intro i j
    obtain ⟨h,e⟩ := projected packed.proofs i
    have read := raw.proof ⟨i.val,h⟩ j
    simpa only [e, ListBuffer.item, layout, BitVec.ofNat_add, BitVec.add_assoc] using read

#print axioms encoded
end Buffers
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
