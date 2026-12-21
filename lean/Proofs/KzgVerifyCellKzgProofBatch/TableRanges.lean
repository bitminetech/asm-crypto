import Proofs.KzgVerifyCellKzgProofBatch.TableImpact
import Proofs.ARM64.ImportedMemoryLocality

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Table
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_valid)
open Crypto.ARM64.Imported (CellsOnRange caller_region_contains_offset)
open PointRow (make)

variable {l : Layout} {v : Input} {k : Stack} {m n : Arm64.Memory}
  {d i j col t : Nat} {proof : Bool}

structure Ranges (l : Layout) (v : Input) (k : Stack) (m n : Arm64.Memory) : Prop where
  frame : ∀ off : Nat, off ≤ 112 → CellsOnRange n m (k.body + BitVec.ofNat 64 off) 8
  column : ∀ col < 2, ∀ i < v.commitments.size, CellsOnRange n m (cell l v col i).base 8
  keys : ∀ i < v.commitments.size, ∀ j : Nat, j < 6 →
    CellsOnRange n m ((source l v i).base + BitVec.ofNat 64 (8*j)) 8

private theorem cells {r : Region} (valid : r.Valid) (eq : Unchanged m n r) (off : Nat)
    (fits : off + 8 ≤ r.bytes) : CellsOnRange n m (r.base + BitVec.ofNat 64 off) 8 := by
  intro j lt
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact eq _ (caller_region_contains_offset _ valid _ (by omega))

theorem Impact.ranges (h : Impact k d (make l v proof i t) m n) (room : Room l v k)
    (ok : (make l v proof i t).Valid) : Ranges l v k m n := by
  constructor
  · intro off small
    have fits := room.space.room
    have valid : k.localFrame.Valid :=
      stackRegion_valid _ _ (by unfold Stack.fits Stack.size at fits; omega)
    exact cells valid (h.localFrame room.space ok.buffer.inside) off
      (Nat.le_trans (by omega : off + 8 ≤ 120) room.frame)
  · intro col bound j lt
    have same := h.unchanged room ok bound
    have inside := room.inside bound lt
    have valid := (room.location bound lt).1
    exact fun a ha => same _ (inside _ (caller_region_contains_offset _ valid a ha))
  · intro j lt z hz
    obtain ⟨valid,inside⟩ := room.space.valid.commitments.item lt
    have eq : Unchanged m n (source l v j) := by
      intro q hit
      have input := inside q hit
      exact h.outside room.space.room q (fun z => room.space.inputs .commitments q ⟨z,input⟩)
        (fun z => (room.space.valid.stable .commitments).1 q ⟨input,ok.buffer.inside q z⟩)
    exact cells valid eq _ (by change 8*z + 8 ≤ 48; omega)

#print axioms Impact.ranges
end Crypto.Kzg.VerifyCellKzgProofBatch.Table
