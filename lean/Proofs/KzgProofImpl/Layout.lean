import Proofs.KzgProofImpl.Request
import Proofs.KzgBatchInverse.Operands

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
namespace Crypto.Kzg.ProofImpl.Request

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.BatchInverse (slot slot_aligned disjoint_part flip_disjoint)

variable {r : Request} {i : Nat}

theorem Aligned.offset (h : r.Aligned) (i : Nat) (aligned : i % 8 = 0) :
    (r.work + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  have := h.scratch
  omega

theorem lagrange_eq (b : Request) : b.lagrange = regionSlice b.setup 0 589824 := by
  simp [lagrange,regionSlice,setup]

theorem Valid.lagrange_valid (h : r.Valid) : r.lagrange.Valid := by
  rw [lagrange_eq]
  exact regionSlice_valid _ _ _ h.setup (by change 0+589824 ≤ 1198368; decide)

theorem Valid.lagrange_inside (h : r.Valid) : ∀ p, r.lagrange.Contains p → r.setup.Contains p := by
  rw [lagrange_eq]
  exact regionSlice_inside _ _ _ h.setup (by change 0+589824 ≤ 1198368; decide)

theorem Valid.roots (h : r.Valid) : r.roots.Valid :=
  regionSlice_valid _ 0 131072 h.scratch (by change 0+131072 ≤ 1310720;decide)

theorem Valid.roots_inside (h : r.Valid) : ∀ p, r.roots.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 0 131072 h.scratch (by change 0+131072 ≤ 1310720;decide)

theorem Aligned.roots (h : r.Aligned) : r.roots.base.toNat % 8 = 0 :=
  h.offset 0 (by decide)

theorem Valid.shifted (h : r.Valid) : r.shifted.Valid :=
  regionSlice_valid _ 131072 131072 h.scratch (by change 131072+131072 ≤ 1310720;decide)

theorem Valid.shifted_inside (h : r.Valid) : ∀ p, r.shifted.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 131072 131072 h.scratch (by change 131072+131072 ≤ 1310720;decide)

theorem Aligned.shifted (h : r.Aligned) : r.shifted.base.toNat % 8 = 0 :=
  h.offset 131072 (by decide)

theorem Valid.denom (h : r.Valid) : r.denom.Valid :=
  regionSlice_valid _ 262144 131072 h.scratch (by change 262144+131072 ≤ 1310720;decide)

theorem Valid.denom_inside (h : r.Valid) : ∀ p, r.denom.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 262144 131072 h.scratch (by change 262144+131072 ≤ 1310720;decide)

theorem Aligned.denom (h : r.Aligned) : r.denom.base.toNat % 8 = 0 :=
  h.offset 262144 (by decide)

theorem Valid.inverses (h : r.Valid) : r.inverses.Valid :=
  regionSlice_valid _ 393216 131072 h.scratch (by change 393216+131072 ≤ 1310720;decide)

theorem Valid.inverses_inside (h : r.Valid) : ∀ p, r.inverses.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 393216 131072 h.scratch (by change 393216+131072 ≤ 1310720;decide)

theorem Aligned.inverses (h : r.Aligned) : r.inverses.base.toNat % 8 = 0 :=
  h.offset 393216 (by decide)

theorem Valid.quotient (h : r.Valid) : r.quotient.Valid :=
  regionSlice_valid _ 524288 131072 h.scratch (by change 524288+131072 ≤ 1310720;decide)

theorem Valid.quotient_inside (h : r.Valid) : ∀ p, r.quotient.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 524288 131072 h.scratch (by change 524288+131072 ≤ 1310720;decide)

theorem Aligned.quotient (h : r.Aligned) : r.quotient.base.toNat % 8 = 0 :=
  h.offset 524288 (by decide)

theorem Valid.space (h : r.Valid) : r.space.Valid :=
  regionSlice_valid _ 655360 393216 h.scratch (by change 655360+393216 ≤ 1310720;decide)

theorem Valid.space_inside (h : r.Valid) : ∀ p, r.space.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 655360 393216 h.scratch (by change 655360+393216 ≤ 1310720;decide)

theorem Aligned.space (h : r.Aligned) : r.space.base.toNat % 8 = 0 :=
  h.offset 655360 (by decide)

theorem Valid.length (h : r.Valid) : r.length.Valid :=
  regionSlice_valid _ 655360 8 h.scratch (by change 655360+8 ≤ 1310720;decide)

theorem Valid.length_inside (h : r.Valid) : ∀ p, r.length.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 655360 8 h.scratch (by change 655360+8 ≤ 1310720;decide)

theorem Aligned.length (h : r.Aligned) : r.length.base.toNat % 8 = 0 :=
  h.offset 655360 (by decide)

theorem Valid.arena (h : r.Valid) : r.arena.Valid :=
  regionSlice_valid _ 655368 168232 h.scratch (by change 655368+168232 ≤ 1310720;decide)

theorem Valid.arena_inside (h : r.Valid) : ∀ p, r.arena.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 655368 168232 h.scratch (by change 655368+168232 ≤ 1310720;decide)

theorem Aligned.arena (h : r.Aligned) : r.arena.base.toNat % 8 = 0 :=
  h.offset 655368 (by decide)

theorem Valid.roots_shifted (h : r.Valid) : r.roots.Disjoint r.shifted :=
  regionSlices_disjoint _ 0 131072 131072 131072 h.scratch (by decide) (by change 131072+131072 ≤ 1310720;decide)

theorem Valid.roots_denom (h : r.Valid) : r.roots.Disjoint r.denom :=
  regionSlices_disjoint _ 0 131072 262144 131072 h.scratch (by decide) (by change 262144+131072 ≤ 1310720;decide)

theorem Valid.roots_inverses (h : r.Valid) : r.roots.Disjoint r.inverses :=
  regionSlices_disjoint _ 0 131072 393216 131072 h.scratch (by decide) (by change 393216+131072 ≤ 1310720;decide)

theorem Valid.roots_quotient (h : r.Valid) : r.roots.Disjoint r.quotient :=
  regionSlices_disjoint _ 0 131072 524288 131072 h.scratch (by decide) (by change 524288+131072 ≤ 1310720;decide)

theorem Valid.roots_space (h : r.Valid) : r.roots.Disjoint r.space :=
  regionSlices_disjoint _ 0 131072 655360 393216 h.scratch (by decide) (by change 655360+393216 ≤ 1310720;decide)

theorem Valid.shifted_denom (h : r.Valid) : r.shifted.Disjoint r.denom :=
  regionSlices_disjoint _ 131072 131072 262144 131072 h.scratch (by decide) (by change 262144+131072 ≤ 1310720;decide)

theorem Valid.shifted_inverses (h : r.Valid) : r.shifted.Disjoint r.inverses :=
  regionSlices_disjoint _ 131072 131072 393216 131072 h.scratch (by decide) (by change 393216+131072 ≤ 1310720;decide)

theorem Valid.shifted_quotient (h : r.Valid) : r.shifted.Disjoint r.quotient :=
  regionSlices_disjoint _ 131072 131072 524288 131072 h.scratch (by decide) (by change 524288+131072 ≤ 1310720;decide)

theorem Valid.shifted_space (h : r.Valid) : r.shifted.Disjoint r.space :=
  regionSlices_disjoint _ 131072 131072 655360 393216 h.scratch (by decide) (by change 655360+393216 ≤ 1310720;decide)

theorem Valid.denom_inverses (h : r.Valid) : r.denom.Disjoint r.inverses :=
  regionSlices_disjoint _ 262144 131072 393216 131072 h.scratch (by decide) (by change 393216+131072 ≤ 1310720;decide)

theorem Valid.denom_quotient (h : r.Valid) : r.denom.Disjoint r.quotient :=
  regionSlices_disjoint _ 262144 131072 524288 131072 h.scratch (by decide) (by change 524288+131072 ≤ 1310720;decide)

theorem Valid.denom_space (h : r.Valid) : r.denom.Disjoint r.space :=
  regionSlices_disjoint _ 262144 131072 655360 393216 h.scratch (by decide) (by change 655360+393216 ≤ 1310720;decide)

theorem Valid.inverses_quotient (h : r.Valid) : r.inverses.Disjoint r.quotient :=
  regionSlices_disjoint _ 393216 131072 524288 131072 h.scratch (by decide) (by change 524288+131072 ≤ 1310720;decide)

theorem Valid.inverses_space (h : r.Valid) : r.inverses.Disjoint r.space :=
  regionSlices_disjoint _ 393216 131072 655360 393216 h.scratch (by decide) (by change 655360+393216 ≤ 1310720;decide)

theorem Valid.quotient_space (h : r.Valid) : r.quotient.Disjoint r.space :=
  regionSlices_disjoint _ 524288 131072 655360 393216 h.scratch (by decide) (by change 655360+393216 ≤ 1310720;decide)

theorem Valid.quotient_length (h : r.Valid) : r.quotient.Disjoint r.length :=
  regionSlices_disjoint _ 524288 131072 655360 8 h.scratch (by decide) (by change 655360+8 ≤ 1310720;decide)

theorem Valid.quotient_arena (h : r.Valid) : r.quotient.Disjoint r.arena :=
  regionSlices_disjoint _ 524288 131072 655368 168232 h.scratch (by decide) (by change 655368+168232 ≤ 1310720;decide)

theorem Valid.length_arena (h : r.Valid) : r.length.Disjoint r.arena :=
  regionSlices_disjoint _ 655360 8 655368 168232 h.scratch (by decide) (by change 655368+168232 ≤ 1310720;decide)

theorem Valid.eval (h : r.Valid) : r.eval.Valid := by
  refine ⟨h.point,h.input,h.space,h.value,?_,disjoint_part h.scratchValue h.space_inside⟩
  rintro p read (area|dest)
  · exact h.fixed p (.inr read) (.inl (h.space_inside p area))
  · exact h.fixed p (.inr read) (.inr (.inr dest))

theorem Aligned.eval (h : r.Aligned) : r.eval.Aligned :=
  ⟨h.point,h.input,h.space,h.value⟩

theorem Valid.hit (h : r.Valid) (hi : i < 4096) : (r.hit i).Valid := by
  have fits : 32*i + 32 ≤ 131072 := by omega
  have src := regionSlice_inside _ _ _ h.roots fits
  have dst := regionSlice_inside _ _ _ h.quotient fits
  refine ⟨regionSlice_valid _ _ _ h.roots fits, h.input,h.value,h.space,
    regionSlice_valid _ _ _ h.quotient fits,?_,flip_disjoint (disjoint_part h.quotient_space dst)⟩
  rintro p (root|poly|y) (work|q)
  · exact h.roots_space p ⟨src p root,work⟩
  · exact h.roots_quotient p ⟨src p root,dst p q⟩
  · exact h.fixed p (.inr (.inr poly)) (.inl (h.space_inside p work))
  · exact h.fixed p (.inr (.inr poly)) (.inl (h.quotient_inside p (dst p q)))
  · exact h.scratchValue p ⟨h.space_inside p work,y⟩
  · exact h.scratchValue p ⟨h.quotient_inside p (dst p q),y⟩

theorem Aligned.hit (h : r.Aligned) (i : Nat) : (r.hit i).Aligned :=
  ⟨slot_aligned _ h.roots i,h.input,h.value,h.space,slot_aligned _ h.quotient i⟩

theorem Valid.batch (h : r.Valid) (count : Region) (v : count.Valid) (len : count.bytes = 8)
    (away : count.Disjoint r.scratch) : (r.batch count.base).Valid := by
  have eq : (r.batch count.base).size = count := by
    cases count
    change _ = 8 at len
    cases len
    rfl
  refine ⟨h.denom,eq.symm ▸ v,h.inverses,?_⟩
  rintro p (read|read) out
  · exact h.denom_inverses p ⟨read,out⟩
  · rw [eq] at read
    exact away p ⟨read,h.inverses_inside p out⟩

theorem Aligned.batch (h : r.Aligned) (count : Address) (align : count.toNat % 8 = 0) :
    (r.batch count).Aligned := ⟨h.denom,align,h.inverses⟩

theorem Valid.linear (h : r.Valid) : r.combination.Valid := by
  refine ⟨by change 144 * 4096 < 2^64; decide,by change 8 ≤ 168232; decide,
    by change 168232 < 2^64; decide,h.lagrange_valid,h.quotient,h.length,h.arena,
    h.out,disjoint_part h.scratchOut h.arena_inside,?_⟩
  rintro p (data|table|count) (work|dest)
  · exact h.fixed p (.inl (h.lagrange_inside p data)) (.inl (h.arena_inside p work))
  · exact h.fixed p (.inl (h.lagrange_inside p data)) (.inr (.inl dest))
  · exact h.quotient_arena p ⟨table,work⟩
  · exact h.scratchOut p ⟨h.quotient_inside p table,dest⟩
  · exact h.length_arena p ⟨count,work⟩
  · exact h.scratchOut p ⟨h.length_inside p count,dest⟩

theorem Aligned.linear (h : r.Aligned) : r.combination.Aligned :=
  ⟨h.setup,h.quotient,h.length,h.arena,h.out⟩

#print axioms Valid.eval
#print axioms Valid.hit
#print axioms Valid.batch
#print axioms Valid.linear
end Crypto.Kzg.ProofImpl.Request
