import Proofs.KzgVerifyCellKzgProofBatch.TotalZero

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Totals
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (write64_cells_outside caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open VerifyBlobKzgProofBatch.StackSlots (same Preserved)
open Table (Prefix Room)
open Crypto.BlsMillerLoop (Stack)

structure Clear (base : Address) (n : Nat) (m t : Arm64.Memory) : Prop where
  zero : Zero t base n
  frame : Preserved base n m t

variable {base : Address} {n i width : Nat} {m t u : Arm64.Memory}

theorem Clear.empty (base : Address) (m : Arm64.Memory) : Clear base 0 m m :=
  ⟨Zero.empty _ _,fun _ _ => rfl⟩

theorem Clear.extend (h : Clear base n m t) (w : Clear (base + BitVec.ofNat 64 n) width t u)
    (fit : n + width < 2^64) : Clear base (n+width) m u := by
  constructor
  · refine h.zero.append width ?_ w.zero
    intro j lt
    unfold Arm64.Memory.read8
    rw [w.frame _ ?_]
    rw [show base + BitVec.ofNat 64 j - (base + BitVec.ofNat 64 n) =
        BitVec.ofNat 64 j - BitVec.ofNat 64 n by bv_omega,
      BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  · intro q away
    refine (w.frame q ?_).trans (h.frame q (by omega))
    rw [show q - (base + BitVec.ofNat 64 n) = q - base - BitVec.ofNat 64 n by bv_omega,
      BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega

theorem Clear.word (base : Address) (m : Arm64.Memory) : Clear base 8 m (m.write64 base 0) := by
  refine ⟨?_,fun q away => write64_cells_outside m base q 0 away⟩
  intro j lt
  have read := read64_byte (m.write64 base 0) base ⟨j,lt⟩
  rw [same] at read
  exact read.symm.trans (by simp)

theorem Clear.outside {l : Layout} {v : Input} {k : Stack} {p : Prefix} {a : Values}
    (h : Clear (area l v).base (32*p.keys.size) m t) (r : Room l v k) (b : Batch p a v)
    (q : Address) (miss : ¬(area l v).Contains q) : t.cells q = m.cells q := by
  have loc : (area l v).Valid := (Columns.usable r.space.valid r.ready 6 (by decide)).valid
  have away := caller_outside_delta _ loc q miss
  change 32*v.commitments.size ≤ _ at away
  have := b.short
  exact h.frame q (by omega)

theorem extent {l : Layout} {v : Input} {k : Stack} {p : Prefix} {a : Values}
    (r : Room l v k) (b : Batch p a v) : 32*p.keys.size < 2^64 := by
  have w := r.space.valid.workspace r.ready.space
  have := w.space
  have fit := w.valid
  have bound := b.short
  unfold Region.Valid at fit
  omega

#print axioms Clear.empty
#print axioms Clear.extend
#print axioms Clear.word
#print axioms Clear.outside
#print axioms extent
end Crypto.Kzg.VerifyCellKzgProofBatch.Totals
