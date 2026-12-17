import Proofs.KzgFk20.Request
import Proofs.KzgBatchInverse.Operands

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
namespace Crypto.Kzg.Fk20.Request

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.BatchInverse (slot slot_aligned disjoint_part flip_disjoint)

variable {r : Request} {i e : Nat}
open G1Fft (pointSlot)

theorem Aligned.offset (h : r.Aligned) (i : Nat) (aligned : i % 8 = 0) :
    (r.work + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  have := h.scratch
  omega


theorem aligned_slice (a : Region) (n k : Nat) (al : a.base.toNat % 8 = 0) (off : n % 8 = 0) :
    (regionSlice a n k).base.toNat % 8 = 0 := by
  rw [regionSlice,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Valid.monomial (h : r.Valid) : r.monomial.Valid :=
  regionSlice_valid _ _ _ h.setup (by change 589824 + 589824 ≤ 1198368;decide)

theorem Valid.monomial_inside (h : r.Valid) : ∀ p, r.monomial.Contains p → r.setup.Contains p :=
  regionSlice_inside _ _ _ h.setup (by change 589824 + 589824 ≤ 1198368;decide)

theorem Aligned.monomial (h : r.Aligned) : r.monomial.base.toNat % 8 = 0 :=
  aligned_slice r.setup _ _ h.setup (by decide)

theorem Valid.extended (h : r.Valid) : r.extended.Valid :=
  regionSlice_valid _ 0 262144 h.scratch (by change 0 + 262144 ≤ 720896;decide)

theorem Valid.extended_inside (h : r.Valid) : ∀ p, r.extended.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 0 262144 h.scratch (by change 0 + 262144 ≤ 720896;decide)

theorem Aligned.extended (h : r.Aligned) : r.extended.base.toNat % 8 = 0 :=
  h.offset 0 (by decide)

theorem Valid.table (h : r.Valid) : r.table.Valid :=
  regionSlice_valid _ 262144 262144 h.scratch (by change 262144 + 262144 ≤ 720896;decide)

theorem Valid.table_inside (h : r.Valid) : ∀ p, r.table.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 262144 262144 h.scratch (by change 262144 + 262144 ≤ 720896;decide)

theorem Aligned.table (h : r.Aligned) : r.table.base.toNat % 8 = 0 :=
  h.offset 262144 (by decide)

theorem Valid.points (h : r.Valid) : r.points.Valid :=
  regionSlice_valid _ 524288 18432 h.scratch (by change 524288 + 18432 ≤ 720896;decide)

theorem Valid.points_inside (h : r.Valid) : ∀ p, r.points.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 524288 18432 h.scratch (by change 524288 + 18432 ≤ 720896;decide)

theorem Aligned.points (h : r.Aligned) : r.points.base.toNat % 8 = 0 :=
  h.offset 524288 (by decide)

theorem Valid.roots (h : r.Valid) : r.roots.Valid :=
  regionSlice_valid _ 542720 4096 h.scratch (by change 542720 + 4096 ≤ 720896;decide)

theorem Valid.roots_inside (h : r.Valid) : ∀ p, r.roots.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 542720 4096 h.scratch (by change 542720 + 4096 ≤ 720896;decide)

theorem Aligned.roots (h : r.Aligned) : r.roots.base.toNat % 8 = 0 :=
  h.offset 542720 (by decide)

theorem Valid.length (h : r.Valid) : r.length.Valid :=
  regionSlice_valid _ 548864 8 h.scratch (by change 548864 + 8 ≤ 720896;decide)

theorem Valid.length_inside (h : r.Valid) : ∀ p, r.length.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ 548864 8 h.scratch (by change 548864 + 8 ≤ 720896;decide)

theorem Aligned.length (h : r.Aligned) : r.length.base.toNat % 8 = 0 :=
  h.offset 548864 (by decide)

theorem Valid.extended_table (h : r.Valid) : r.extended.Disjoint r.table :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (by change 262144 + 262144 ≤ 720896;decide)

theorem Valid.extended_points (h : r.Valid) : r.extended.Disjoint r.points :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (by change 524288 + 18432 ≤ 720896;decide)

theorem Valid.extended_roots (h : r.Valid) : r.extended.Disjoint r.roots :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (by change 542720 + 4096 ≤ 720896;decide)

theorem Valid.extended_length (h : r.Valid) : r.extended.Disjoint r.length :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (by change 548864 + 8 ≤ 720896;decide)

theorem Valid.table_points (h : r.Valid) : r.table.Disjoint r.points :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (by change 524288 + 18432 ≤ 720896;decide)

theorem Valid.table_roots (h : r.Valid) : r.table.Disjoint r.roots :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (by change 542720 + 4096 ≤ 720896;decide)

theorem Valid.table_length (h : r.Valid) : r.table.Disjoint r.length :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (by change 548864 + 8 ≤ 720896;decide)

theorem Valid.points_roots (h : r.Valid) : r.points.Disjoint r.roots :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (by change 542720 + 4096 ≤ 720896;decide)

theorem Valid.points_length (h : r.Valid) : r.points.Disjoint r.length :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (by change 548864 + 8 ≤ 720896;decide)

theorem Valid.roots_length (h : r.Valid) : r.roots.Disjoint r.length :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (by change 548864 + 8 ≤ 720896;decide)


theorem width_le (e : Nat) : width e ≤ 4096 := Nat.sub_le _ _
theorem linear_size (e : Nat) : G1Lincomb.required (width e) ≤ 168232 := by
  have := width_le e
  unfold G1Lincomb.required
  omega

theorem fits (e : Nat) : 548872 + G1Lincomb.required (width e) ≤ 720896 := by
  have := linear_size e
  omega

theorem Valid.arena (h : r.Valid) (e : Nat) : (r.arena e).Valid :=
  regionSlice_valid _ _ _ h.scratch (fits e)
theorem Valid.arena_inside (h : r.Valid) (e : Nat) :
    ∀ p, (r.arena e).Contains p → r.scratch.Contains p :=
  regionSlice_inside _ _ _ h.scratch (fits e)
theorem Aligned.arena (h : r.Aligned) (e : Nat) : (r.arena e).base.toNat % 8 = 0 :=
  h.offset 548872 (by decide)

theorem Valid.points_arena (h : r.Valid) (e : Nat) : r.points.Disjoint (r.arena e) :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (fits e)

theorem Valid.length_arena (h : r.Valid) (e : Nat) : r.length.Disjoint (r.arena e) :=
  regionSlices_disjoint _ _ _ _ _ h.scratch (by decide) (fits e)

theorem Valid.point (h : r.Valid) (hi : i < 128) : (pointSlot r.points i).Valid :=
  regionSlice_valid _ _ _ h.points (by change 144 * i + 144 ≤ 18432;omega)

theorem Valid.point_inside (h : r.Valid) (hi : i < 128) :
    ∀ p, (pointSlot r.points i).Contains p → r.points.Contains p :=
  regionSlice_inside _ _ _ h.points (by change 144 * i + 144 ≤ 18432;omega)

theorem Aligned.point (h : r.Aligned) (i : Nat) : (pointSlot r.points i).base.toNat % 8 = 0 :=
  aligned_slice _ _ _ h.points (by omega)

theorem Valid.proof (h : r.Valid) (hi : i < 128) : (proofSlot r.out i).Valid :=
  regionSlice_valid _ _ _ h.out (by change 48 * i + 48 ≤ 6144;omega)

theorem Valid.proof_inside (h : r.Valid) (hi : i < 128) :
    ∀ p, (proofSlot r.out i).Contains p → r.out.Contains p :=
  regionSlice_inside _ _ _ h.out (by change 48 * i + 48 ≤ 6144;omega)

theorem Aligned.proof (h : r.Aligned) (i : Nat) : (proofSlot r.out i).base.toNat % 8 = 0 :=
  aligned_slice r.out _ _ h.out (by omega)

theorem coeff_fit (he : e < 63) : 32 * start e + 32 * width e ≤ 131072 := by
  unfold width start
  omega

theorem Valid.coeffs_inside (h : r.Valid) (he : e < 63) :
    ∀ p, (r.coeffs e).Contains p → r.input.Contains p :=
  regionSlice_inside _ _ _ h.input (coeff_fit he)

theorem data_eq (r : Request) (e : Nat) : (r.combination e).data = r.bases e := by
  simp [combination,G1Lincomb.Request.data,bases,regionSlice]

theorem Valid.data_inside (h : r.Valid) (e : Nat) :
    ∀ p, (r.combination e).data.Contains p → r.setup.Contains p := by
  rw [data_eq]
  exact fun p hit => h.monomial_inside p (regionSlice_inside _ _ _ h.monomial
    (show 0 + 144 * width e ≤ 589824 by have := width_le e;omega) p hit)

theorem Valid.linear (h : r.Valid) (he : e < 63) : (r.combination e).Valid := by
  have sm := linear_size e
  have wide := width_le e
  have lt : e < 128 := by omega
  refine ⟨?_,?_,?_,?_,regionSlice_valid _ _ _ h.input (coeff_fit he),h.length,
    h.arena e,h.point lt,?_,?_⟩
  · change 144 * width e < 2^64
    omega
  · change 8 ≤ G1Lincomb.required (width e)
    unfold G1Lincomb.required
    omega
  · change G1Lincomb.required (width e) < 2^64
    omega
  · rw [data_eq]
    exact regionSlice_valid _ _ _ h.monomial (by change 0 + 144 * width e ≤ 589824;omega)
  · exact fun p hit => h.points_arena e p ⟨h.point_inside lt p hit.2,hit.1⟩
  rintro p (data|table|count) (work|dest)
  · exact h.fixed p (.inl (h.data_inside e p data)) (.inl (h.arena_inside e p work))
  · exact h.fixed p (.inl (h.data_inside e p data)) (.inl (h.points_inside p (h.point_inside lt p dest)))
  · exact h.fixed p (.inr (h.coeffs_inside he p table)) (.inl (h.arena_inside e p work))
  · exact h.fixed p (.inr (h.coeffs_inside he p table)) (.inl (h.points_inside p (h.point_inside lt p dest)))
  · exact h.length_arena e p ⟨count,work⟩
  · exact h.points_length p ⟨h.point_inside lt p dest,count⟩

theorem Aligned.linear (h : r.Aligned) (e : Nat) : (r.combination e).Aligned :=
  ⟨h.monomial,aligned_slice r.input (32 * start e) (32 * width e) h.input (by omega),h.length,h.arena e,h.point e⟩

#print axioms Valid.linear
end Crypto.Kzg.Fk20.Request
