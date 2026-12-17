import Proofs.KzgG1Lincomb.Protect
import Proofs.ARM64.ImportedEntryInterference

set_option autoImplicit false
namespace Crypto.Kzg.G1Lincomb

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Outside slot)
open Crypto.Kzg.G1Fft (Frame HasPoint same_point pointSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset entry_read64_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open EthLib.Cryptography.Bls (G1)
variable {r : Request} {f : Stack} {i j d : Nat} {m t : Arm64.Memory} {x : Point}

theorem Enough.space_live (l : Enough r f) (hi : i < 258) (p : Address)
    (h : (r.space i).Contains p) : r.writable p :=
  .inl (regionSlice_inside _ _ _ l.valid.scratch (l.space_fit hi) p h)

theorem Enough.place_live (l : Enough r f) (hi : i < 258) (p : Address)
    (h : (r.place i).Contains p) : r.writable p := by
  unfold Request.place at h
  split at h
  · exact .inr h
  · exact l.space_live hi p h

theorem Enough.place_stack (l : Enough r f) (hi : i < 258) : (r.place i).Disjoint f.area :=
  fun p q => l.apart p (.inr (l.place_live hi p q.1)) q.2

theorem Enough.keep_stack (l : Enough r f) (hi : i < 258) (g : Outside f.area m t)
    (v : HasPoint m (r.place i) x) : HasPoint t (r.place i) x :=
  v.move (same_point (l.place hi).valid (l.place hi).width
    (fun p hp => g p (fun hit => l.place_stack hi p ⟨hp,hit⟩)))

theorem Enough.keep_canonical (l : Enough r f) (hi : i < 258) (hj : j < r.n)
    (g : Frame f (r.converted j) m t) (v : HasPoint m (r.place i) x) : HasPoint t (r.place i) x :=
  v.move (same_point (l.place hi).valid (l.place hi).width
    (fun p hp => g p (fun hit => (l.place hi).above p ⟨hp,hit⟩)
      (fun hit => l.converted_place hj hi p ⟨hit,hp⟩)))

theorem Enough.keep_add (l : Enough r f) (hi : i < 258)
    (g : Frame f r.temp m t) (v : HasPoint m (r.place i) x) : HasPoint t (r.place i) x :=
  v.move (same_point (l.place hi).valid (l.place hi).width
    (fun p hp => g p (fun hit => (l.place hi).above p ⟨hp,hit⟩)
      (fun hit => l.temp_place hi p ⟨hit,hp⟩)))

theorem converted_base (r : Request) (j : Nat) :
    (r.converted j).base = r.work + 8#64 + BitVec.ofNat 64 (32*j) := by
  simp only [Request.converted,regionSlice,Request.scratch,BitVec.ofNat_add,BitVec.add_assoc]

theorem space_base (r : Request) (j : Nat) :
    (r.space j).base = r.temp.base + BitVec.ofNat 64 (144*j) := by
  simp only [Request.temp,Request.space,regionSlice,Request.scratch,Nat.mul_zero,Nat.add_zero,BitVec.ofNat_add,BitVec.add_assoc]

theorem place_base (r : Request) (hj : 0 < j) :
    (r.place j).base = r.temp.base + BitVec.ofNat 64 (144*j) := by
  rw [Request.place,if_neg (Nat.ne_of_gt hj),space_base]

def localSlot (f : Stack) (i : Nat) : Region := ⟨f.low + BitVec.ofNat 64 i,8⟩

variable (l : FrameFit f) (room : 24 + f.saved ≤ f.caller)
include l room

theorem local_valid (hi : i+8 ≤ 24) : (localSlot f i).Valid := by
  rw [show localSlot f i = f.part (f.child + i) 8 from (f.base i 8).symm]
  exact l.extent _ _ (by unfold Stack.bytes;omega)

theorem local_inside (hi : i+8 ≤ 24) : ∀ p, (localSlot f i).Contains p → f.workspace.Contains p := by
  rw [show localSlot f i = f.part (f.child + i) 8 from (f.base i 8).symm]
  exact l.subset _ _ _ _ (by omega) (by omega) l.workspace_fits

theorem local_area (hi : i+8 ≤ 24) : ∀ p, (localSlot f i).Contains p → f.area.Contains p :=
  fun p hp => l.inside _ _ l.workspace_fits p (local_inside l room hi p hp)

theorem local_split (hi : i+8 ≤ j) (hj : j+8 ≤ 24) :
    (localSlot f i).Disjoint (localSlot f j) := by
  rw [show localSlot f i = f.part (f.child + i) 8 from (f.base i 8).symm,
      show localSlot f j = f.part (f.child+j) 8 from (f.base j 8).symm]
  exact l.separate _ _ _ _ (by omega) (by unfold Stack.bytes;omega)

theorem local_same (hi : i+8 ≤ 24) (g : ∀ p, (localSlot f i).Contains p → t.cells p = m.cells p) :
    t.read64 (f.low + BitVec.ofNat 64 i) = m.read64 (f.low + BitVec.ofNat 64 i) :=
  entry_read64_cells _ _ _ (fun k hk => g _ (caller_region_contains_offset _ (local_valid l room hi) k hk))

end Crypto.Kzg.G1Lincomb
