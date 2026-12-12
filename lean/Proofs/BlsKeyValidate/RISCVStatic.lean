import Proofs.BlsKeyValidate.RISCVCaller

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Crypto.BlsKeyValidate.RISCV64

open Crypto.RISCV64 (CPU Addr MemorySchedule)
open Crypto.Baseline (Region)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.ARM64.Imported (CellsOnRange canExec_cells_eq readSized_cells_eq read8_of_cell caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.BlsKeyValidatePoint.RISCV64 (ParserStaticImage ParserImage parserStatic parserBase literal_word_fits
  literal_inverse_fits granted_one subgroupBase subgroupStatic SubgroupStaticImage subgroupTemplate subgroup_template_stack
  subgroup_code_admission subgroup_product_admission subgroup_sum_admission subgroup_scalar_fixed)
open Crypto.BlsG1InSubgroup.RISCV64 (RegionCells scalarLiteral ScalarLiteralLoaded betaLiteral)

theorem parser_static {base : Addr} {s u : CPU}
    (image : ParserStaticImage base s)
    (cells : ∀ p, parserStatic base p → u.mem.cells p = s.mem.cells p)
    : ParserStaticImage base u := by
  have codeCells (i : ParserImage) : CellsOnRange u.mem s.mem (i.address (parserBase base))
      (Crypto.Keccak256.byteLength i.bytes + 2) := by
    intro j hj
    exact cells _ (.inl ⟨i, caller_region_contains_offset (i.area (parserBase base)) (image.placed i).window.noWrap j hj⟩)
  refine ⟨?_, ?_, image.aligned, image.validLiteral, image.alignedLiteral, ?_, ?_, ?_⟩
  · intro i j hj
    have byte := read8_of_cell _ (codeCells i j (by omega))
    exact (congrArg UInt8.ofBitVec byte).trans (image.loaded i j hj)
  · intro i
    have place := image.placed i
    exact ⟨place.window, (canExec_cells_eq _ _ _ _ (codeCells i)).trans place.executable, place.packed⟩
  · intro k p hp
    exact ((granted_one (cells p (.inr ⟨k,hp⟩))).1).trans (image.readLiteral k p hp)
  · intro k
    let r := BlsG1Uncompress.RISCV64.linkedLiteral (parserBase base) k
    have v : (⟨r.base, 48⟩ : Region).Valid := by
      have a : r.base.toNat + r.bytes ≤ 2^64 := image.validLiteral k
      have b : 48 ≤ r.bytes := literal_word_fits _ k
      change r.base.toNat + 48 ≤ 2^64
      omega
    apply Eq.trans (words_agree u.mem s.mem v ?_) (image.words k)
    intro p hit
    apply cells p (.inr ⟨k, ?_⟩)
    have b : 48 ≤ r.bytes := literal_word_fits _ k
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + 48 at hit
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.bytes
    omega
  · intro k member
    let r := BlsG1Uncompress.RISCV64.linkedLiteral (parserBase base) k
    have cmp : CellsOnRange u.mem s.mem (r.base + 48#64) 8 := by
      intro i hi
      have b : 56 ≤ r.bytes := literal_inverse_fits _ k member
      have address : r.base + 48#64 + BitVec.ofNat 64 i = r.base + BitVec.ofNat 64 (48 + i) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [address]
      exact cells _ (.inr ⟨k, caller_region_contains_offset r (image.validLiteral k) _ (by omega)⟩)
    exact (readSized_cells_eq _ _ _ .X64 true cmp).trans (image.inverse k member)

theorem subgroup_static {base : Addr} {s t : CPU}
    (image : SubgroupStaticImage base s) (sp : t.reg 2#5 = s.reg 2#5)
    (cells : ∀ p, subgroupStatic base s p → t.mem.cells p = s.mem.cells p) :
    SubgroupStaticImage base t := by
  let u := subgroupTemplate t
  have usp : u.reg 2#5 = s.reg 2#5 - 272#64 := (subgroup_template_stack t).trans (by rw [sp])
  have same : BlsG1InSubgroup.RISCV64.fullStack u = BlsG1InSubgroup.RISCV64.fullStack (subgroupTemplate s) := by
    simp only [BlsG1InSubgroup.RISCV64.fullStack, usp, subgroup_template_stack]
  let env : MemorySchedule (BlsG1InSubgroup.RISCV64.scopeAt (subgroupBase base) u).protected :=
    ⟨fun _ c => c.mem, fun _ _ _ _ => rfl⟩
  have preserved (p : Addr) (hit : subgroupStatic base s p) : u.mem.cells p = s.mem.cells p := cells p hit
  obtain ⟨wrapper, product, sum⟩ := subgroup_code_admission (env := env) image preserved
  have beta : RegionCells (betaLiteral (subgroupBase base)) s t :=
    fun p h => cells p (.inr (.inr (.inl h)))
  have scalar : RegionCells (scalarLiteral (subgroupBase base)) s t :=
    fun p h => cells p (.inr (.inl h))
  have scalarValue : ScalarLiteralLoaded (subgroupBase base) t := by
    have valid := image.scalar.scalar.valid
    have w0 := scalar.word valid 0 (by change 8 ≤ 32; decide)
    have w1 := scalar.word valid 8 (by change 16 ≤ 32; decide)
    have w2 := scalar.word valid 16 (by change 24 ≤ 32; decide)
    have w3 := scalar.word valid 24 (by change 32 ≤ 32; decide)
    simp only [BitVec.add_zero] at w0
    unfold ScalarLiteralLoaded Crypto.P256.ModAdd.RISCV64.readLimbs at *
    rw [w0, show _ = _ from w1, show _ = _ from w2, show _ = _ from w3]
    exact image.scalarValue
  have mul := subgroup_product_admission image same preserved product
  have add := subgroup_sum_admission image same preserved sum
  refine ⟨image.aligned, wrapper.image, wrapper.place, ?_, product.place, ?_, sum.place,
    subgroup_scalar_fixed usp image.scalar preserved, scalarValue, beta.readable image.betaRead,
    image.beta.preserved (fun j hj => beta.offset image.betaRead.valid hj)⟩
  · exact ⟨mul.codeAligned, mul.code, mul.codeValid, mul.executable, mul.codeApart, mul.poolValid,
      mul.poolAligned, mul.poolApart, mul.poolRead, mul.constants, mul.inverse⟩
  · exact ⟨add.codeAligned, add.code, add.codeValid, add.executable, add.codeApart, add.poolAligned,
      add.poolApart, add.pool, add.constants⟩

end Crypto.BlsKeyValidate.RISCV64
