import Proofs.BlsHashToG2.Layout
import Proofs.BlsHashToG2Point.Whole

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsHashToG2

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsXmd.ARM64 (addr)

structure Space (l : Layout) (top : Address) (depth : Nat) : Prop where
  valid : l.Valid
  available : depth ≤ top.toNat
  scratch : (stackRegion top depth).Disjoint l.scratch
  output : (stackRegion top depth).Disjoint l.out

variable {l : Layout} {top p : Address} {depth child : Nat}
  {m n : Arm64.Memory} {msg : Input l.child l.msg} {dst : Input l.child l.dst}

namespace Space
variable (h : Space l top depth)
include h

theorem stack : (stackRegion top depth).Valid := stackRegion_valid _ _ h.available

theorem sub (size : child ≤ depth) (hit : (stackRegion top child).Contains p) :
    (stackRegion top depth).Contains p := by
  have eq : regionSlice (stackRegion top depth) (depth-child) child = stackRegion top child := by
    rw [stackRegion_slice _ _ _ _ (by omega),Nat.sub_sub_self size]
    rfl
  apply regionSlice_inside _ (depth-child) child h.stack (by change depth-child+child ≤ depth; omega)
  rw [eq]
  exact hit

theorem smaller (size : child ≤ depth) : (stackRegion top child).Valid :=
  stackRegion_valid _ _ (Nat.le_trans size h.available)

theorem worker (fits : l.fits) {saved : Nat} (bound : saved + child ≤ depth) :
    BlsHashToG2Point.Room l.child (BlsHashToG2Point.savedAt top saved) child := by
  apply h.valid.room fits
  · have eq := Crypto.HMACSHA256.frame_base_end top saved (by have := h.available;omega)
    unfold BlsHashToG2Point.savedAt
    have := h.available
    omega
  · intro q hit
    apply h.scratch q
    refine ⟨h.sub bound ?_,hit.2⟩
    have k := hit.1
    rw [← BlsHashToG2Point.XmdSpace.lower] at k
    exact regionSlice_inside _ 0 child (h.smaller bound) (by change 0+child ≤ saved+child; omega) q k

end Space

structure Contents (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (m : Arm64.Memory) : Prop where
  message : msg.Encoded m
  domain : dst.Encoded m
  capacity : m.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes

structure Frame (top : Address) (depth : Nat) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  outside : ∀ p, ¬(stackRegion top depth).Contains p → n.cells p = m.cells p

theorem Contents.saved (v : Space l top depth) (h : Contents l msg dst m)
    (a : msg.region.Disjoint (stackRegion top depth)) (b : dst.region.Disjoint (stackRegion top depth))
    (f : Frame top depth m n) : Contents l msg dst n := by
  have same : Same m n l.scratch := fun p hit => f.outside p (fun k => v.scratch p ⟨k,hit⟩)
  refine ⟨msg.keep h.message (fun p hit => f.outside p (fun k => a p ⟨hit,k⟩)),
    dst.keep h.domain (fun p hit => f.outside p (fun k => b p ⟨hit,k⟩)),?_⟩
  have size := same.word v.valid.scratch 0 v.valid.header
  simpa only [addr, BitVec.add_zero, h.capacity] using size

theorem Contents.needed (h : Contents l msg dst m) :
    m.read64 (msg.region.base + 16#64) + m.read64 (dst.region.base + 16#64) + 4096#64 =
      BitVec.ofNat 64 (required l.msg l.dst) := by
  have x : m.read64 (msg.region.base + 16#64) = BitVec.ofNat 64 l.msg.size := h.message.count
  have y : m.read64 (dst.region.base + 16#64) = BitVec.ofNat 64 l.dst.size := h.domain.count
  rw [x,y,required,show 4096+l.msg.size+l.dst.size = l.msg.size+l.dst.size+4096 by omega,
    BitVec.ofNat_add,BitVec.ofNat_add]

theorem shorter (v : l.Valid) {size bound : Address}
    (a : size = BitVec.ofNat 64 l.scratch.bytes) (b : bound = BitVec.ofNat 64 (required l.msg l.dst)) :
    size.toNat < bound.toNat ↔ ¬l.fits := by
  rw [a,b,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt v.size,Nat.mod_eq_of_lt v.no_wrap]
  exact not_le.symm

#print axioms Space.stack
#print axioms Space.sub
#print axioms Space.smaller
#print axioms Space.worker
#print axioms Contents.saved
#print axioms Contents.needed
#print axioms shorter

end Crypto.BlsHashToG2
