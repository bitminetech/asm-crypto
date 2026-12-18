import Proofs.BlsHashToG2Point.Memory
import Proofs.BlsClearCofactor.Layout
import Proofs.BlsXmd.Layout

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsG2Double (pointRegion)

structure Layout where
  work : Region
  point : Address
  msg : ByteArray
  dst : ByteArray

structure Layout.Valid (l : Layout) : Prop where
  work : l.work.Valid
  point : (pointRegion l.point).Valid
  /-- L0 callers either supply a separate output, or keep the temporary
      point in the reserved slot between Q1 and the cofactor workspace. -/
  placement : l.work.Disjoint (pointRegion l.point) ∨ l.point = l.work.base + 1416#64
  scratchAligned : l.work.base.toNat % 8 = 0
  pointAligned : l.point.toNat % 8 = 0
  capacity : 4088 + l.msg.size + l.dst.size ≤ l.work.bytes
  domain : BlsXmd.HashDomain l.msg l.dst

/-- XMD scratch, the first field element and cofactor temporaries have disjoint lifetimes.
    Addition likewise reuses affine output space after both isogenies. -/
inductive Block where
  | length | buffer | xmd | chunk (i : Fin 4) | u (i : Fin 2) | limb (i : Fin 4)
  | xy (i : Fin 2) | q (i : Fin 2) | sum | clear
  deriving DecidableEq

def Block.offset : Block → Nat
  | .length => 0
  | .buffer => 8
  | .xmd | .clear => 1704
  | .chunk i => 32 + 64*i.val
  | .u i => if i.val = 0 then 1704 else 352
  | .limb i => if i.val < 2 then 1704 + 48*i.val else 352 + 48*(i.val-2)
  | .xy i => 448 + 192*i.val
  | .q i => 832 + 288*i.val
  | .sum => 448

def Block.bytes (l : Layout) : Block → Nat
  | .length => 8
  | .buffer => 280
  | .xmd => 696 + l.msg.size + l.dst.size
  | .chunk _ => 64
  | .u _ => 96
  | .limb _ => 48
  | .xy _ => 192
  | .q _ | .sum => 288
  | .clear => 1440

def Layout.area (l : Layout) (b : Block) := regionSlice l.work b.offset (b.bytes l)
def Layout.addr (l : Layout) (b : Block) := (l.area b).base

variable {l : Layout} {b c : Block}

theorem Block.fits (h : l.Valid) (b : Block) : b.offset + b.bytes l ≤ l.work.bytes := by
  have space := h.capacity
  cases b <;> simp only [offset,bytes] <;> (try split_ifs) <;> omega

theorem Layout.Valid.area (h : l.Valid) (b : Block) : (l.area b).Valid :=
  regionSlice_valid _ _ _ h.work (b.fits h)

theorem Layout.Valid.inside (h : l.Valid) (b : Block) (p : Address) :
    (l.area b).Contains p → l.work.Contains p :=
  regionSlice_inside _ _ _ h.work (b.fits h) p

theorem Layout.Valid.apart (h : l.Valid) (b : Block) : (l.area b).Disjoint (pointRegion l.point) := by
    rcases h.placement with separate | slot
    · exact fun p hit => separate p ⟨h.inside b p hit.1,hit.2⟩
    rw [slot]
    change (l.area b).Disjoint (regionSlice l.work 1416 288)
    have side : b.offset + b.bytes l ≤ 1416 ∨ 1416 + 288 ≤ b.offset := by
      cases b <;> simp only [Block.offset,Block.bytes] <;> (try split_ifs) <;> omega
    rcases side with before | after
    · exact regionSlices_disjoint _ _ _ _ _ h.work before (by have := h.capacity; omega)
    · exact fun p hit => regionSlices_disjoint _ _ _ _ _ h.work after (b.fits h) p ⟨hit.2,hit.1⟩

theorem Layout.Valid.ordered (h : l.Valid) (order : b.offset + b.bytes l ≤ c.offset) :
    (l.area b).Disjoint (l.area c) :=
  regionSlices_disjoint _ _ _ _ _ h.work order (c.fits h)

theorem Layout.Valid.aligned (h : l.Valid) (b : Block) : (l.addr b).toNat % 8 = 0 := by
  have e : (BitVec.ofNat 64 b.offset).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    cases b <;> simp only [Block.offset] <;> (try split_ifs) <;> omega
  change (l.work.base + BitVec.ofNat 64 b.offset).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,h.scratchAligned,e]

theorem Layout.Valid.cofactor (h : l.Valid) :
    BlsClearCofactor.Buffers (l.addr .sum) (l.addr .clear) l.point :=
  ⟨h.area .sum,h.point,h.area .clear,
    (fun p e => h.ordered (b := .sum) (c := .clear) (by change 448 + 288 ≤ 1704; decide) p ⟨e.2,e.1⟩),
    h.apart .clear,(fun p e => h.apart .sum p ⟨e.2,e.1⟩),
    h.aligned .sum,h.aligned .clear,h.pointAligned⟩

theorem Layout.Valid.xmd (h : l.Valid) :
    BlsXmd.workspace l.msg.size l.dst.size ≤ (l.area .xmd).bytes ∧
    (l.area .length).Disjoint (l.area .buffer) ∧ (l.area .buffer).Disjoint (l.area .xmd) :=
  ⟨(BlsXmd.workspace_required _ _).1,h.ordered (by change 0 + 8 ≤ 8; decide),h.ordered (by change 8 + 280 ≤ 1704; decide)⟩

#print axioms Block.fits
#print axioms Layout.Valid.area
#print axioms Layout.Valid.inside
#print axioms Layout.Valid.apart
#print axioms Layout.Valid.ordered
#print axioms Layout.Valid.aligned
#print axioms Layout.Valid.cofactor
#print axioms Layout.Valid.xmd

end Crypto.BlsHashToG2Point
