import Proofs.KzgG1Fft.Transfer
import Proofs.KzgG1Fft.Engine
import Proofs.KzgBatchInverse.Unchanged

set_option autoImplicit false
namespace Crypto.Kzg.G1Fft
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Outside scalar_same residue)
open Crypto.Kzg.FrInverse (encodeValue encode_decodeValue)
open Crypto.ARM64.Imported (caller_region_contains_offset write64_cells_outside caller_outside_delta)

structure Intact (r : Request) (f : Stack) (m t : Arm64.Memory) : Prop where
  outside : ∀ p, ¬f.area.Contains p → ¬r.writable p → t.cells p = m.cells p
  perm : ∀ p, t.perm p = m.perm p

structure Protected (r : Request) (f : Stack) (m t : Arm64.Memory) : Prop extends Intact r f m t where
  saved : ∀ p, f.savedArea.Contains p → t.cells p = m.cells p

variable {r : Request} {f : Stack} {c : Cursor} {m n t : Arm64.Memory} {i : Nat} {a : Region}

theorem Intact.refl (r : Request) (f : Stack) (m : Arm64.Memory) : Intact r f m m :=
  ⟨fun _ _ _ => rfl,fun _ => rfl⟩

theorem Intact.trans (h : Intact r f m n) (g : Intact r f n t) : Intact r f m t :=
  ⟨fun p a b => (g.outside p a b).trans (h.outside p a b),fun p => (g.perm p).trans (h.perm p)⟩

theorem Intact.root (h : Intact r f m t) (l : Layout r f) (x : r.Inputs m) (hc : c.Valid r.k) :
    residue t (factor r c).base = encodeValue (factors r.roots m c.root) := by
  have valid := l.root hc
  have same := scalar_same valid.valid valid.width (m := t) (n := m) (fun p hp =>
    h.outside p (l.apart p (.inl (l.valid.root hc.root p hp))) (l.valid.fixed p (l.valid.root hc.root p hp)))
  rw [same,factors,encode_decodeValue _ (x.roots c.root hc.root)]
  rfl

theorem Protected.same (eq : t = m) : Protected r f m t := by
  subst t
  exact ⟨Intact.refl _ _ _, fun _ _ => rfl⟩

theorem Protected.stack (out : Outside f.area m t)
    (perm : ∀ p, t.perm p = m.perm p)
    (save : ∀ p, f.savedArea.Contains p → t.cells p = m.cells p) : Protected r f m t :=
  ⟨⟨fun p hp _ => out p hp,perm⟩,save⟩

theorem Protected.child (l : Layout r f) {op : Site} (hc : c.Valid r.k)
    (frame : Frame f (op.dest r f c) m t) (perm : ∀ p, t.perm p = m.perm p) :
    Protected r f m t := by
  have z := (l.blocks hc op).z
  refine ⟨⟨fun p hp hq => frame p (mt (l.child p) hp) (fun hit =>
    (z.writable p hit).elim hq hp),perm⟩,?_⟩
  have split : f.callee.Disjoint f.savedArea :=
    l.good.separate _ _ _ _ (by have := l.fits;unfold Stack.bytes;omega) (by have := l.fits;unfold Stack.bytes;omega)
  exact fun p hp => frame p (fun a => split p ⟨a,hp⟩) (fun a => z.saved p ⟨a,hp⟩)

def wordRegion (a : Region) (i : Nat) : Region := ⟨wordAt a.base i,8⟩

theorem word_valid (ha : a.Valid) (w : a.bytes = 144) (hi : i < 18) :
    (wordRegion a i).Valid ∧ ∀ p, (wordRegion a i).Contains p → a.Contains p := by
  have fit : 8 * i + 8 ≤ a.bytes := by omega
  exact ⟨Crypto.HMACSHA256.regionSlice_valid _ _ _ ha fit,
    Crypto.HMACSHA256.regionSlice_inside _ _ _ ha fit⟩

theorem word_aligned (align : a.base.toNat % 8 = 0) (i : Nat) :
    (wordAt a.base i).toNat % 8 = 0 := by
  simp only [wordAt,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Protected.copy (l : Layout r f) (hc : c.Valid r.k) (hi : i < 18)
    (eq : t = transferWord (buffer f) (loSlot r c) m i) (perm : ∀ p, t.perm p = m.perm p) : Protected r f m t := by
  subst t
  have z := l.data hc.lo
  obtain ⟨v,inside⟩ := word_valid z.valid z.width hi
  have out : Outside (wordRegion (loSlot r c) i) m (transferWord (buffer f) (loSlot r c) m i) :=
    fun p hp => write64_cells_outside _ _ _ _ (caller_outside_delta _ v p hp)
  exact ⟨⟨fun p _ hp => out p (mt (fun h => l.valid.dataSlot hc.lo p (inside p h)) hp),
    perm⟩,fun p hp => out p (fun hit => z.saved p ⟨inside p hit,hp⟩)⟩

theorem Layout.limit (l : Layout r f) : (buffer f).base.toNat + 144 < 2^64 := by
  have g := l.good.room
  have fit := l.fits
  unfold Stack.bytes at g
  simp only [buffer,localSlot,Stack.low,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  have := f.top.isLt
  omega

#print axioms Protected.copy
#print axioms Protected.child
end Crypto.Kzg.G1Fft
