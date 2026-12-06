import Proofs.BlsFp6Inverse.ARMMultiply

namespace Crypto.BlsFp6Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.ARM64 (BinaryAccess)
open Crypto.BlsFp2Add.ARM64 (offset high_outside)
open Crypto.BlsFpInverse.ARM64 (modulusArea)
open Crypto.BlsFp2Inverse.ARM64 (inverseAt)

private theorem lane_offset (high : Bool) : offset high = BitVec.ofNat 64 (if high then 48 else 0) := by
  cases high <;> rfl

private theorem laneFits (high : Bool) (i : Fin 6) :
    (if high then 48 else 0) + i.val * 8 + 8 ≤ 96 := by
  have bound := i.isLt
  cases high <;> simp <;> omega

def scalarPool (base : Address) := modulusArea (inverseAt (inverseBase base))

theorem binary_access {base : Address} (c : Invocation base) {s : State}
    (out a b : Operand) (ctx : Context base c.cpu s)
    (x : s.readReg64 .x1 = a.address (layout c.cpu)) (y : s.readReg64 .x2 = b.address (layout c.cpu))
    (z : s.readReg64 .x0 = out.address (layout c.cpu))
    (readA : a.group ≠ .result) (readB : b.group ≠ .result) (writeOut : out.group ≠ .input)
    (canonA : reduced (read (layout c.cpu) s.mem a)) (canonB : reduced (read (layout c.cpu) s.mem b)) :
    BinaryAccess s (scalarPool base).base := by
  let l := layout c.cpu
  let dst := out.address l
  have valid := valid_layout c
  have validOut := out.valid valid
  have short : (Region.mk dst 48).Valid := by
    change dst.toNat + 96 ≤ 2^64 at validOut
    change dst.toNat + 48 ≤ 2^64
    omega
  have aliases (op : Operand) : dst = op.address l ∨ (out.region l).Disjoint (op.region l) := by
    by_cases same : out = op
    · exact .inl (congrArg (Operand.address l) same)
    · exact .inr (Operand.disjoint valid same)
  refine ⟨?_, ?_, ?_, ?_, (constant_fields c ctx).2.2.1.trans c.modulusValue, ?_, ?_, ?_, ?_, ?_⟩
  · intro high lane
    rw [x, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ (a.valid valid) (ctx.readOperand c a readA) _ _ (laneFits high lane)
  · intro high lane
    rw [y, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ (b.valid valid) (ctx.readOperand c b readB) _ _ (laneFits high lane)
  · intro high lane
    rw [z, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ (out.valid valid) (ctx.writeOperand c out writeOut) _ _ (laneFits high lane)
  · intro lane
    exact caller_region_read _ _ c.modulusValid
      (fun p h => ctx.read p (c.readConstants p (.inl (.inr (.inr h))))) _ _
      (by change _ ≤ 56; have := lane.isLt; omega)
  · rw [x]
    exact canonA
  · rw [y]
    exact canonB
  · rw [x, z]
    exact high_outside _ _ (out.valid valid) (a.valid valid) (aliases a)
  · rw [y, z]
    exact high_outside _ _ (out.valid valid) (b.valid valid) (aliases b)
  · intro lane
    rw [z]
    apply caller_outside_delta _ short
    intro clash
    let addr := (scalarPool base).base + BitVec.ofNat 64 lane.val
    have pool : (scalarPool base).Contains addr := caller_region_contains_offset _ c.modulusValid lane.val (by change _ < 56; have := lane.isLt; omega)
    apply c.noConstantWrite _ (writable_op c out writeOut _ ?_) (.inl (.inr (.inr pool)))
    change dst.toNat ≤ addr.toNat ∧ addr.toNat < dst.toNat + 48 at clash
    change dst.toNat ≤ addr.toNat ∧ addr.toNat < dst.toNat + 96
    exact ⟨clash.1, by have := clash.2; omega⟩

private def scalarParent (base : Address) : Address :=
  multiplyBase base - BitVec.ofInt 64 Crypto.BlsFp6Mul.arm64MulDelta

private theorem scalar_add (base : Address) :
    scalarParent base + BitVec.ofInt 64 Crypto.BlsFp6Mul.arm64AddDelta =
      childBase base arm64AddDelta := by
  unfold scalarParent multiplyBase childBase
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem scalar_sub (base : Address) :
    scalarParent base + BitVec.ofInt 64 Crypto.BlsFp6Mul.arm64SubDelta =
      childBase base arm64SubDelta := by
  unfold scalarParent multiplyBase childBase
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem parent_pool (base : Address) :
    (Crypto.BlsFp6Mul.ARM64.constants (scalarParent base)).base = (scalarPool base).base := by
  unfold Crypto.BlsFp6Mul.ARM64.constants scalarPool
  rw [show scalarParent base + BitVec.ofInt 64 Crypto.BlsFp6Mul.arm64MulDelta =
      multiplyBase base from BitVec.sub_add_cancel _ _, multiply_constants]

theorem addition_operands {base : Address} {s : State} (pc : s.pc = childBase base arm64AddDelta)
    (ready : BinaryAccess s (scalarPool base).base) (high : Bool) :
    Crypto.BlsFp2Add.ARM64.Operands high {s with pc := s.pc + BitVec.ofNat 64 (Crypto.BlsFp2Add.ARM64.phaseStart high)} :=
  Crypto.BlsFp6Mul.ARM64.addition_operands ((scalar_add base).symm ▸ pc) ((parent_pool base).symm ▸ ready) high

theorem subtraction_operands {base : Address} {s : State} (pc : s.pc = childBase base arm64SubDelta)
    (ready : BinaryAccess s (scalarPool base).base) (high : Bool) :
    Crypto.BlsFp2Sub.ARM64.Operands high {s with pc := s.pc + BitVec.ofNat 64 (Crypto.BlsFp2Sub.ARM64.phaseStart high)} :=
  Crypto.BlsFp6Mul.ARM64.subtraction_operands ((scalar_sub base).symm ▸ pc) ((parent_pool base).symm ▸ ready) high

theorem add_pool {base : Address} {s : State} (pc : s.pc = childBase base arm64AddDelta) (high : Bool) :
    Crypto.BlsFp2Add.ARM64.constantAddr high {s with pc := s.pc + BitVec.ofNat 64 (Crypto.BlsFp2Add.ARM64.phaseStart high)} = (scalarPool base).base :=
  (Crypto.BlsFp6Mul.ARM64.add_pool ((scalar_add base).symm ▸ pc) high).trans (parent_pool base)

theorem subtract_pool {base : Address} {s : State} (pc : s.pc = childBase base arm64SubDelta) (high : Bool) :
    Crypto.BlsFp2Sub.ARM64.constantAddr high {s with pc := s.pc + BitVec.ofNat 64 (Crypto.BlsFp2Sub.ARM64.phaseStart high)} = (scalarPool base).base :=
  (Crypto.BlsFp6Mul.ARM64.subtract_pool ((scalar_sub base).symm ▸ pc) high).trans (parent_pool base)

end Crypto.BlsFp6Inverse.ARM64
