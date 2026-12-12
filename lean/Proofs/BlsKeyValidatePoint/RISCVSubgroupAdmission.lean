import Proofs.BlsKeyValidatePoint.RISCVSubgroupFixed
import Proofs.BlsKeyValidatePoint.Reference

set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr MemorySchedule)
open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard ChunkCodePlacement ScheduledCode RAMWindow)
open Crypto.Baseline (BorrowScope Region)
open Crypto.BlsG1InSubgroup.RISCV64 (ScalarFixedResources ScalarLiteralLoaded FieldValue betaAddr betaLiteral
  scalarLiteral wrapperRegion scopeAt productAnchor sumBase EntryContext EntryMemory RunInput RegionCells StackFrame)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength CodeLoaded)
open EthLib.Cryptography.Bls (G1 Fp)

abbrev SubgroupImage := Crypto.BlsG1InSubgroup.Image.riscvInstructions
abbrev productImage := Crypto.BlsFpMul.Standard.riscvInstructions
abbrev sumImage := Crypto.BlsFpAdd.StandardImage.riscvInstructions
abbrev productCode (base : Addr) (s : CPU) :=
  Crypto.BlsFpMul.RISCV64.StandardCall.codeRegion (productAnchor (subgroupBase base) s).pc
abbrev productPool (base : Addr) (s : CPU) :=
  Crypto.BlsFpMul.RISCV64.StandardCall.constantRegion (productAnchor (subgroupBase base) s)
abbrev sumCode (base : Addr) := Crypto.BlsFpAdd.RISCV64.Standard.codeRegion (sumBase (subgroupBase base))
abbrev sumPool (base : Addr) := Crypto.BlsFpAdd.RISCV64.Standard.modulusRegion (sumBase (subgroupBase base))

structure SubgroupStaticImage (base : Addr) (s : CPU) : Prop where
  aligned : (subgroupBase base).toNat % 8 = 0
  wrapper : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) (subgroupBase base) SubgroupImage
  wrapperPlace : ChunkCodePlacement SubgroupImage (subgroupBase base) s.mem
  product : BlsG1InSubgroup.RISCV64.Product.FixedResources (subgroupBase base) (subgroupTemplate s) s
  productPlace : ChunkCodePlacement productImage (productAnchor (subgroupBase base) s).pc s.mem
  sum : BlsG1InSubgroup.RISCV64.Sum.FixedResources (subgroupBase base) (subgroupTemplate s) s
  sumPlace : ChunkCodePlacement sumImage (sumBase (subgroupBase base)) s.mem
  scalar : ScalarFixedResources (subgroupBase base) (subgroupTemplate s)
  scalarValue : ScalarLiteralLoaded (subgroupBase base) s
  betaRead : Crypto.P256.PointLoad.ARM64.Readable s.mem (betaLiteral (subgroupBase base))
  beta : FieldValue s (betaAddr (subgroupBase base)) G1.beta

theorem subgroup_code_admission {base : Addr} {s t : CPU}
    {env : MemorySchedule (scopeAt (subgroupBase base) t).protected}
    (image : SubgroupStaticImage base s)
    (cells : ∀ p, subgroupStatic base s p → t.mem.cells p = s.mem.cells p) :
    (ScheduledCode env SubgroupImage (subgroupBase base) t) ∧
      (ScheduledCode env productImage (productAnchor (subgroupBase base) t).pc t) ∧
      (ScheduledCode env sumImage (sumBase (subgroupBase base)) t) := by
  refine ⟨code_across_cells (env := env) image.wrapper image.wrapperPlace ?_ ?_,
    code_across_cells (env := env) image.product.code image.productPlace ?_ ?_,
    code_across_cells (env := env) image.sum.code image.sumPlace ?_ ?_⟩
  · intro j hj
    have hit := caller_region_contains_offset (wrapperRegion (subgroupBase base)) image.wrapperPlace.window.noWrap j hj
    exact .inl (.inr (.inr (.inr (.inr (.inl hit)))))
  · intro j hj
    have hit := caller_region_contains_offset (wrapperRegion (subgroupBase base)) image.wrapperPlace.window.noWrap j hj
    exact cells _ (.inr (.inr (.inr (.inl hit))))
  · intro j hj
    have hit := caller_region_contains_offset (productCode base t) image.product.codeValid j hj
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inl hit))))))
  · intro j hj
    have hit := caller_region_contains_offset (productCode base s) image.product.codeValid j hj
    exact cells _ (.inr (.inr (.inr (.inr (.inl hit)))))
  · intro j hj
    have hit := caller_region_contains_offset (sumCode base) image.sum.codeValid j hj
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit))))))))
  · intro j hj
    have hit := caller_region_contains_offset (sumCode base) image.sum.codeValid j hj
    exact cells _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))

theorem subgroup_product_admission {base : Addr} {s t : CPU}
    {env : MemorySchedule (scopeAt (subgroupBase base) t).protected}
    (image : SubgroupStaticImage base s)
    (same : BlsG1InSubgroup.RISCV64.fullStack t = BlsG1InSubgroup.RISCV64.fullStack (subgroupTemplate s))
    (cells : ∀ p, subgroupStatic base s p → t.mem.cells p = s.mem.cells p)
    (code : ScheduledCode env productImage (productAnchor (subgroupBase base) t).pc t) :
    BlsG1InSubgroup.RISCV64.Product.FixedResources (subgroupBase base) t t := by
  have pool : RegionCells (productPool base t) s t :=
    fun p h => cells p (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  refine ⟨image.aligned, code.image, image.product.codeValid, code.place.executable,
    same.symm ▸ image.product.codeApart, image.product.poolValid, image.product.poolAligned,
    same.symm ▸ image.product.poolApart, ?_, ?_, ?_⟩
  · intro p h
    exact ((granted_one (pool p h)).1).trans (image.product.poolRead p h)
  · exact (pool.limbs image.product.poolValid (by change 48 ≤ 56; decide)).trans image.product.constants
  · exact (pool.word image.product.poolValid 48 (by change 48+8 ≤ 56; decide)).trans image.product.inverse

theorem subgroup_sum_admission {base : Addr} {s t : CPU}
    {env : MemorySchedule (scopeAt (subgroupBase base) t).protected}
    (image : SubgroupStaticImage base s)
    (same : BlsG1InSubgroup.RISCV64.fullStack t = BlsG1InSubgroup.RISCV64.fullStack (subgroupTemplate s))
    (cells : ∀ p, subgroupStatic base s p → t.mem.cells p = s.mem.cells p)
    (code : ScheduledCode env sumImage (sumBase (subgroupBase base)) t) :
    BlsG1InSubgroup.RISCV64.Sum.FixedResources (subgroupBase base) t t := by
  have pool : RegionCells (sumPool base) s t :=
    fun p h => cells p (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))
  refine ⟨image.aligned, code.image, image.sum.codeValid, code.place.executable,
    same.symm ▸ image.sum.codeApart, image.sum.poolAligned, same.symm ▸ image.sum.poolApart,
    ⟨image.sum.pool.extent, fun p h => ((granted_one (pool p h)).1).trans (image.sum.pool.read p h)⟩, ?_⟩
  exact (pool.limbs image.sum.pool.extent (by change 48 ≤ 48; decide)).trans image.sum.constants

theorem subgroup_run_admission {base : Addr} {s before t : CPU}
    {env : MemorySchedule (scopeAt (subgroupBase base) t).protected} {machine : Machine}
    {point : BlsG1Neg.Point}
    (h : CallerMemory s) (image : SubgroupStaticImage base s)
    (entry : SubgroupEntered base s before t) (sp : before.reg 2#5 = s.reg 2#5 - 272#64)
    (cells : ∀ p, subgroupStatic base s p → t.mem.cells p = s.mem.cells p)
    (apart : ∀ p, (fullStack s).Contains p → subgroupStatic base s p → False)
    (read : ∀ p, (fullStack s).Contains p → t.mem.canRead p 1 = true)
    (write : ∀ p, (fullStack s).Contains p → t.mem.canWrite p 1 = true)
    (readPoint : BlsG1Uncompress.RISCV64.readPoint t.mem (pointSlot s).base = point)
    (parsed : BlsG1Uncompress.reference (BlsG1Uncompress.RISCV64.callerBytes s) = some point)
    (ram : ∀ p, (scopeAt (subgroupBase base) t).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine t) :
    RunInput (subgroupBase base) t env machine (BlsG1Double.decode point) := by
  have valid := full_stack_valid h
  have ⟨stack, pointReg, flagReg⟩ := subgroup_regions sp entry
  have spFinal := entry.stack.trans sp
  have same : BlsG1InSubgroup.RISCV64.fullStack t = BlsG1InSubgroup.RISCV64.fullStack (subgroupTemplate s) :=
    stack.trans (stack_slices (subgroup_template_stack s)).1.symm
  have stackInside (p : Addr) (hit : (BlsG1InSubgroup.RISCV64.fullStack t).Contains p) :
      (fullStack s).Contains p :=
    slice_inside _ 0 2496 valid (by change 2496 ≤ 2768; decide) (by decide) p (stack ▸ hit)
  have pointInside (p : Addr) (hit : (BlsG1InSubgroup.RISCV64.originalPoint t).Contains p) :
      (fullStack s).Contains p :=
    slice_inside _ 2496 144 valid (by change 2640 ≤ 2768; decide) (by decide) p (show (pointSlot s).Contains p from pointReg ▸ hit)
  have flagInside (p : Addr) (hit : (BlsG1InSubgroup.RISCV64.resultRegion t).Contains p) :
      (fullStack s).Contains p :=
    slice_inside _ 2640 8 valid (by change 2648 ≤ 2768; decide) (by decide) p (show (flagSlot s).Contains p from flagReg ▸ hit)
  obtain ⟨wrapper, product, sum⟩ := subgroup_code_admission (env := env) image cells
  have betaCells : RegionCells (betaLiteral (subgroupBase base)) s t :=
    fun p hit => cells p (.inr (.inr (.inl hit)))
  have stackValid : (BlsG1InSubgroup.RISCV64.fullStack t).Valid := by
    rw [stack]
    exact slice_valid _ 0 2496 valid (by change 2496 ≤ 2768; decide) (by decide)
  have pointValid : (BlsG1InSubgroup.RISCV64.originalPoint t).Valid := by
    rw [pointReg]
    exact slice_valid _ 2496 144 valid (by change 2640 ≤ 2768; decide) (by decide)
  have alignSP : (t.reg 2#5).toNat % 16 = 0 := by
    rw [spFinal, BlsFpFromBytes.StandardRISCV64.stack_sub _ (by have := h.room; omega)]
    have := h.stackAlign
    omega
  have alignPoint : (t.reg 10#5).toNat % 8 = 0 := by
    have sameSP : t.reg 10#5 = t.reg 2#5 := by
      rw [entry.point, spFinal]
      unfold pointSlot slice fullStack
      dsimp only
      bv_omega
    rw [sameSP]
    omega
  have memory : EntryMemory (subgroupBase base) t :=
    ⟨alignSP, alignPoint, stackValid, ⟨pointValid, fun p hit => read p (pointInside p hit)⟩,
      betaCells.readable image.betaRead, by
        rw [stack, pointReg]
        exact slices_disjoint _ 0 2496 2496 144 valid (by decide) (by change 2640 ≤ 2768; decide) (by decide) (by decide),
      fun p hit => apart p (stackInside p hit.1) (.inr (.inr (.inl hit.2))),
      fun p hit => read p (stackInside p hit), fun p hit => write p (stackInside p hit)⟩
  have context : EntryContext (subgroupBase base) t env machine :=
    ⟨memory, wrapper, image.wrapperPlace.window.noWrap,
      fun p hit => apart p (stackInside p hit.1) (.inr (.inr (.inr (.inl hit.2)))), product,
      subgroup_product_admission image same cells product, sum, subgroup_sum_admission image same cells sum,
      ram, board, state⟩
  have scalarCells : RegionCells (scalarLiteral (subgroupBase base)) s t :=
    fun p hit => cells p (.inr (.inl hit))
  have scalarValid := image.scalar.scalar.valid
  have scalarValue : ScalarLiteralLoaded (subgroupBase base) t := by
    have w0 := scalarCells.word scalarValid 0 (by change 8 ≤ 32; decide)
    have w1 := scalarCells.word scalarValid 8 (by change 16 ≤ 32; decide)
    have w2 := scalarCells.word scalarValid 16 (by change 24 ≤ 32; decide)
    have w3 := scalarCells.word scalarValid 24 (by change 32 ≤ 32; decide)
    simp only [BitVec.add_zero] at w0
    unfold ScalarLiteralLoaded Crypto.P256.ModAdd.RISCV64.readLimbs at *
    rw [w0, show _ = _ from w1, show _ = _ from w2, show _ = _ from w3]
    exact image.scalarValue
  have ⟨canonical, curve⟩ := BlsG1Decode.uncompress_point_valid parsed
  have coords : BlsG1Double.pointValue t.mem (t.reg 10#5) = BlsG1Double.coordinates (BlsG1Double.decode point) := by
    rw [BlsG1Double.point_value, entry.point,
      show BlsG1Double.readPoint t.mem (pointSlot s).base = point from readPoint,
      BlsG1Double.decode_coordinates _ canonical]
  refine ⟨context, entry.pc, image.aligned, subgroup_scalar_fixed spFinal image.scalar cells, scalarValue,
    image.beta.preserved (fun j hj => betaCells.offset image.betaRead.valid hj), coords, curve, ?_, ?_,
    fun p hit => write p (flagInside p hit), ?_, ?_, ?_⟩
  · rw [flagReg]
    exact slice_valid _ 2640 8 valid (by change 2648 ≤ 2768; decide) (by decide)
  · have address : t.reg 11#5 = t.reg 2#5 + 144#64 := by
      rw [entry.flag, spFinal]
      unfold flagSlot slice fullStack
      dsimp only
      bv_omega
    rw [address]
    bv_omega
  · rw [stack, flagReg]
    exact slices_disjoint _ 0 2496 2640 8 valid (by decide) (by change 2648 ≤ 2768; decide) (by decide) (by decide)
  · intro p hit
    exact apart p (flagInside p hit.2) (.inr (.inr (.inr (.inl hit.1))))
  · have aligned := image.aligned
    rw [entry.link]
    unfold subgroupBase at aligned
    bv_omega

#print axioms subgroup_run_admission

end Crypto.BlsKeyValidatePoint.RISCV64
