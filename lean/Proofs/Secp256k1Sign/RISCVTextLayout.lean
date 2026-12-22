import Proofs.Secp256k1Sign.RISCVKeepsText
import Proofs.Secp256k1Sign.RISCVSailPath

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent codeEnd image callerImage)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64
open Crypto.Keccak256 (byteLength)
open PointAdd.RISCV64 (fieldImage)
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000

open Crypto.RISCV64.Linked (Images Loaded)
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq caller_region_contains_offset)

def Placed {I : Type} (imgs : Images I) (s : CPU) : Prop :=
  ∀ r, ChunkCodePlacement (imgs.bytes r) (imgs.address r) s.mem

def fieldAddr (base : Addr) (j : Fin 9) := base + destination (operation (scalarSite j))

structure TextLayout (base : Addr) (s : CPU) : Prop where
  loaded : ImagesLoaded base s
  parent : Placed (program base) s
  product : Placed (PointMul.RISCV64.imagesAt (base + destination .multiply)) s
  inverse : Placed (PointAffine.RISCV64.imagesAt (base + destination .affine)) s
  field : ∀ j, (∃ b, (scalarAt j).right = some b) →
    Crypto.Keccak256.CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) (fieldAddr base j) (fieldImage (fieldKind j)) ∧
    ChunkCodePlacement (fieldImage (fieldKind j)) (fieldAddr base j) s.mem
  digest : EntrySailText (base + destination .mac) s
  window : EntrySailPlacement (base + destination .mac)
  immutable : ∀ p, linkedText base p → ((s.mem.perm p).w && !(s.mem.perm p).x) = false

variable {base : Addr} {s t u : CPU}

private theorem retain {I : Type} {imgs : Images I} (code : Loaded imgs s.mem) (place : Placed imgs s)
    (eq : ∀ p, padded imgs p → t.mem.cells p = s.mem.cells p) :
    Loaded imgs t.mem ∧ Placed imgs t := by
  have cells (r : I) (j : Nat) (h : j < byteLength (imgs.bytes r) + 2) := eq _ ⟨r,j,h,rfl⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells r i (by omega)))).trans (code.bytes r i hi)
  · intro r i hi
    simpa only [Arm64.Memory.perm,cells r i (by omega)] using code.readOnly r i hi
  · intro r
    exact ⟨(place r).window,(canExec_cells_eq _ _ _ _ (cells r)).trans (place r).executable,(place r).packed⟩

private theorem retain_digest {a : Addr} (h : EntrySailText a s) (place : EntrySailPlacement a)
    (eq : ∀ p, linkedCode a p ∨ hmacSailPaddedText a p → t.mem.cells p = s.mem.cells p) :
    EntrySailText a t := by
  have shaFits : codeEnd + 2 ≤ image.size := by decide +kernel
  have cells (j : Nat) (hj : j < image.size) :
      t.mem.cells (shaAddress a + BitVec.ofNat 64 j) = s.mem.cells (shaAddress a + BitVec.ofNat 64 j) :=
    eq _ (.inl (.inl (caller_region_contains_offset (callerImage (shaAddress a)) place.sha.noWrap j hj)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj
    exact (read8_of_cell _ (cells j hj)).trans (h.shaLoaded j hj)
  · intro j hj
    simpa only [Arm64.Memory.perm,cells j hj] using h.shaReadOnly j hj
  · exact (canExec_cells_eq _ _ _ _ (fun j hj => cells j (Nat.lt_of_lt_of_le hj shaFits))).trans h.shaExec
  · intro r family
    exact (canExec_cells_eq _ _ _ _ (fun j hj =>
      eq _ (.inr ⟨r,family,j,hj,rfl⟩))).trans (h.localExec r family)
  · intro r family j
    exact (read8_of_cell _ (eq _ (.inr ⟨r,family,r.image.size + j.val,by omega,rfl⟩))).trans (h.suffix r family j)

theorem TextLayout.after (h : TextLayout base s) (pres : KeepsText (borrowScope base u) s t) :
    TextLayout base t := by
  have eq (p) (hp : linkedText base p) := pres p (.inl (.inl hp)) (h.immutable p hp)
  obtain ⟨a,b⟩ := retain (t := t) h.loaded.parent h.parent (fun p hp => eq p (.inr (.inr (.inl hp))))
  obtain ⟨c,d⟩ := retain (t := t) h.loaded.product h.product (fun p hp => eq p (.inr (.inr (.inr (.inl hp)))))
  obtain ⟨e,f⟩ := retain (t := t) h.loaded.inverse h.inverse (fun p hp => eq p (.inr (.inr (.inr (.inr (.inl hp))))))
  refine ⟨⟨a,c,e⟩,b,d,f,?_,retain_digest h.digest h.window (fun p hp =>
    eq p (hp.elim Or.inl (fun x => .inr (.inl x)))),h.window,?_⟩
  · intro j active
    obtain ⟨code,place⟩ := h.field j active
    have cells (i : Nat) (hi : i < byteLength (fieldImage (fieldKind j)) + 2) :=
      eq (fieldAddr base j + BitVec.ofNat 64 i) (.inr (.inr (.inr (.inr (.inr ⟨j,active,i,hi,rfl⟩)))))
    refine ⟨?_,place.window,(canExec_cells_eq _ _ _ _ cells).trans place.executable,place.packed⟩
    intro i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells i (by omega)))).trans (code i hi)
  · intro p hp
    simpa only [Arm64.Memory.perm,eq p hp] using h.immutable p hp

end Crypto.Secp256k1.Sign.RISCV64
