import Proofs.BlsPairingCheck.Layout

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged Pairs Acc Stack aligned_plus)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsMillerLoop (record table Buffers addr)
variable {l : Layout} {s : Region} {m n : Arm64.Memory} {i j k : Nat} {a : Word}

theorem Frame.acc (v : Frame l s) : (record l.work).Valid := by
  have h : l.work.toNat + 4608 ≤ 2^64 := v.scratch
  change l.work.toNat + 576 ≤ 2^64
  omega

theorem Layout.acc_in (l : Layout) : Within (record l.work) l.scratch :=
  fun _ h => ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by decide : 576 ≤ 4608) _)⟩

theorem Frame.temp (v : Frame l s) : (record l.temp).Valid :=
  slice_valid l.scratch 576 576 v.scratch (by change _ ≤ 4608;decide) (by decide)

theorem Frame.temp_in (v : Frame l s) : Within (record l.temp) l.scratch :=
  slice_inside l.scratch 576 576 v.scratch (by change _ ≤ 4608;decide) (by decide)

theorem Frame.pool (v : Frame l s) : (⟨l.pool,1056⟩ : Region).Valid :=
  slice_valid l.scratch 3456 1056 v.scratch (by change _ ≤ 4608;decide) (by decide)

theorem Frame.pool_in (v : Frame l s) : Within (⟨l.pool,1056⟩ : Region) l.scratch :=
  slice_inside l.scratch 3456 1056 v.scratch (by change _ ≤ 4608;decide) (by decide)

theorem Frame.queue (v : Frame l s) (small : k ≤ 4) : (table l.queue k).Valid := by
  have fit := slice_valid l.scratch 1152 2304 v.scratch (by change _ ≤ 4608;decide) (by decide)
  change l.queue.toNat + 2304 ≤ 2^64 at fit
  change l.queue.toNat + 576*k ≤ 2^64
  omega

theorem Frame.queue_in (v : Frame l s) (small : k ≤ 4) : Within (table l.queue k) l.scratch := by
  intro p h
  apply slice_inside l.scratch 1152 2304 v.scratch (by change _ ≤ 4608;decide) (by decide) p
  exact ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by change 576*k ≤ 2304;omega) _)⟩

theorem Frame.row (v : Frame l s) (hi : i < 4) : (record (l.row i)).Valid :=
  BlsMillerLoop.row_valid (v.queue (Nat.le_refl 4)) hi

theorem Frame.row_in (v : Frame l s) (hi : i < 4) : Within (record (l.row i)) l.scratch :=
  fun _ h => v.queue_in (Nat.le_refl 4) _ (BlsMillerLoop.row_inside (v.queue (Nat.le_refl 4)) hi h)

theorem Frame.loop_valid (v : Frame l s) (hk : 0 < k) (small : k ≤ 4) : (l.loop k).Valid := by
  refine ⟨hk,v.temp,v.queue small,v.pool,?_,?_,?_⟩
  · exact slices_disjoint l.scratch 576 576 1152 (576*k) v.scratch (by decide)
      (by change _ ≤ 4608;omega) (by decide) (by omega)
  · exact slices_disjoint l.scratch 576 576 3456 1056 v.scratch (by decide) (by change _ ≤ 4608;decide) (by decide) (by decide)
  · exact slices_disjoint l.scratch 1152 (576*k) 3456 1056 v.scratch (by omega)
      (by change _ ≤ 4608;decide) (by omega) (by decide)

theorem Frame.loop_frame {child : Region} (v : Frame l s) (fit : child.Valid) (inside : Within child s)
    (hk : 0 < k) (small : k ≤ 4) : BlsMillerLoop.Frame (l.loop k) child :=
  ⟨v.loop_valid hk small,fit,inside.disjoint (v.queue_in small) v.scratchStack,
    inside.disjoint v.temp_in v.scratchStack,inside.disjoint v.pool_in v.scratchStack⟩

theorem Frame.before_row (v : Frame l s) (hi : i < 4) :
    (table l.queue i).Disjoint (record (l.row i)) := by
  have valid : l.queue.toNat + 576*4 ≤ 2^64 := v.queue (Nat.le_refl 4)
  have atRow : (l.row i).toNat = l.queue.toNat + 576*i := by
    rw [Layout.row,addr,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 576*i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  intro p h
  have bound : p.toNat < l.queue.toNat + 576*i := h.1.2
  have lower : (l.row i).toNat ≤ p.toNat := h.2.1
  omega

#print axioms Frame.acc
#print axioms Layout.acc_in
#print axioms Frame.temp
#print axioms Frame.temp_in
#print axioms Frame.pool
#print axioms Frame.pool_in
#print axioms Frame.queue
#print axioms Frame.queue_in
#print axioms Frame.row
#print axioms Frame.row_in
#print axioms Frame.loop_valid
#print axioms Frame.loop_frame
#print axioms Frame.before_row

end Crypto.BlsPairingCheck
