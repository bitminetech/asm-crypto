import Proofs.P256ModPow.RISCVCopies
import Proofs.P256ModMul.RISCVInvocation
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.P256.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.RISCV64 (Footprints savedStack load_limbs_outside read_outside_stack Inputs
  initialModulus initialInverse initialLeft initialRight)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def workArea (s : CPU) : Region := ⟨s.reg 2 - 32#64, 96⟩
def nestedStack (s : CPU) : Region := regionSlice (workArea s) 0 32
def inputSlot (s : CPU) : Region := regionSlice (workArea s) 32 32
def resultSlot (s : CPU) : Region := regionSlice (workArea s) 64 32
def exponentRegion (s : CPU) : Region := ⟨s.reg 18, 32⟩
def tableRegion (s : CPU) : Region := ⟨s.reg 19, 40⟩

def ProductSite.operandSlot (site : ProductSite) (s : CPU) : Region :=
  if site.isSquare then resultSlot s else inputSlot s

theorem input_slot_base (s : CPU) : (inputSlot s).base = s.reg 2 := by
  change s.reg 2 - 32#64 + 32#64 = _
  exact BitVec.sub_add_cancel ..

theorem result_slot_base (s : CPU) : (resultSlot s).base = s.reg 2 + 32#64 := by
  change s.reg 2 - 32#64 + 64#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem ProductSite.operand_base (site : ProductSite) (s : CPU) :
    (site.operandSlot s).base = s.reg 2 + site.rightOffset := by
  cases site
  · exact result_slot_base _
  · simpa only [ProductSite.rightOffset, BitVec.add_zero] using input_slot_base s

structure RoundLayout (s : CPU) : Prop where
  stack : (workArea s).Valid
  exponent : (exponentRegion s).Valid
  table : (tableRegion s).Valid
  separateExponent : (workArea s).Disjoint (exponentRegion s)
  separateTable : (workArea s).Disjoint (tableRegion s)

abbrev accumulator (s : CPU) := (readLimbs s.mem (resultSlot s).base).value
abbrev multiplicand (s : CPU) := (readLimbs s.mem (inputSlot s).base).value
abbrev modulus (s : CPU) := (readLimbs s.mem (tableRegion s).base).value
abbrev inverse (s : CPU) := (s.mem.read64 ((tableRegion s).base + 32#64)).toNat
abbrev exponentValue (s : CPU) := (readLimbs s.mem (exponentRegion s).base).value

structure RoundReady (s : CPU) : Prop where
  geometry : RoundLayout s
  modulo : Modulus (modulus s) (inverse s)
  baseReduced : multiplicand s < modulus s
  productReduced : accumulator s < modulus s

namespace RoundLayout
variable {s : CPU} (geo : RoundLayout s)
include geo

theorem spill_valid : (nestedStack s).Valid := regionSlice_valid _ _ _ geo.stack (by change 32 ≤ 96; decide)
theorem left_valid : (inputSlot s).Valid := regionSlice_valid _ _ _ geo.stack (by change 64 ≤ 96; decide)
theorem result_valid : (resultSlot s).Valid := regionSlice_valid _ _ _ geo.stack (by change 96 ≤ 96; decide)

theorem other_valid (site : ProductSite) : (site.operandSlot s).Valid := by
  cases site
  · exact geo.result_valid
  · exact geo.left_valid

theorem spill_separate : (nestedStack s).Disjoint (resultSlot s) :=
  regionSlices_disjoint _ _ _ _ _ geo.stack (by decide) (by change 96 ≤ 96; decide)

theorem spill_operand (site : ProductSite) : (nestedStack s).Disjoint (site.operandSlot s) := by
  cases site
  · exact geo.spill_separate
  · exact regionSlices_disjoint _ _ _ _ _ geo.stack (by decide) (by change 64 ≤ 96; decide)

theorem spill_table : (nestedStack s).Disjoint (tableRegion s) :=
  disjoint_subsets geo.separateTable
    (regionSlice_inside _ _ _ geo.stack (by change 32 ≤ 96; decide)) (fun _ h => h)

end RoundLayout

structure ChildBinding (site : ProductSite) (s t : CPU) : Prop where
  stack : Crypto.P256.ModMul.RISCV64.stackRegion t = nestedStack s
  destination : Crypto.P256.ModMul.RISCV64.resultRegion t = resultSlot s
  lhs : Crypto.P256.ModMul.RISCV64.leftRegion t = resultSlot s
  rhs : Crypto.P256.ModMul.RISCV64.rightRegion t = site.operandSlot s
  table : Crypto.P256.ModMul.RISCV64.constantRegion t = tableRegion s
  memory : t.mem = s.mem

theorem ProductSite.child_binding (site : ProductSite) {s : CPU} {base : Addr}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) : ChildBinding site s (site.callee s) := by
  obtain ⟨_, _, stack, dst, lhs, rhs, table, mem⟩ := site.enters s base pc
  constructor
  · simp only [Crypto.P256.ModMul.RISCV64.stackRegion, savedStack, stack, nestedStack,
      regionSlice, workArea, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
  · exact congrArg (fun p => Region.mk p 32) (dst.trans (result_slot_base s).symm)
  · exact congrArg (fun p => Region.mk p 32) (lhs.trans (result_slot_base s).symm)
  · cases site <;> exact congrArg (fun p => Region.mk p 32) (rhs.trans (ProductSite.operand_base _ s).symm)
  · exact congrArg (fun p => Region.mk p 40) table
  · exact mem

theorem ChildBinding.footprints {site : ProductSite} {s t : CPU} (binding : ChildBinding site s t)
    (geo : RoundLayout s) : Footprints t := by
  rcases binding with ⟨stack, result, a, b, table, _⟩
  constructor
  · rw [stack]; exact geo.spill_valid
  · rw [result]; exact geo.result_valid
  · rw [a]; exact geo.result_valid
  · rw [b]; exact geo.other_valid site
  · rw [table]; exact geo.table
  · rw [stack, result]; exact geo.spill_separate
  · rw [stack, a]; exact geo.spill_separate
  · rw [stack, b]; exact geo.spill_operand site
  · rw [stack, table]; exact geo.spill_table

structure ChildValues (site : ProductSite) (s t : CPU) : Prop where
  table : initialModulus t = modulus s
  inverse : initialInverse t = inverse s
  lhs : initialLeft t = accumulator s
  rhs : initialRight t = (readLimbs s.mem (site.operandSlot s).base).value

theorem ChildBinding.values {site : ProductSite} {s t : CPU} (bind : ChildBinding site s t)
    (geo : RoundLayout s) : ChildValues site s t := by
  let ranges := bind.footprints geo
  have table := load_limbs_outside t ranges.stack _ ranges.constants ranges.constantsSeparate
    (by change 32 ≤ 40; decide)
  have left := load_limbs_outside t ranges.stack _ ranges.left ranges.leftSeparate
    (by change 32 ≤ 32; decide)
  have right := load_limbs_outside t ranges.stack _ ranges.right ranges.rightSeparate
    (by change 32 ≤ 32; decide)
  have inv := read_outside_stack t ranges.stack _ ranges.constants ranges.constantsSeparate 32
    (by change 40 ≤ 40; decide)
  constructor
  · rw [initialModulus, ← show (Crypto.P256.ModMul.RISCV64.constantRegion t).base = t.reg 13 by rfl,
      table, bind.table, bind.memory]
  · rw [initialInverse, ← show (Crypto.P256.ModMul.RISCV64.constantRegion t).base = t.reg 13 by rfl,
      inv, bind.table, bind.memory]
  · rw [initialLeft, ← show (Crypto.P256.ModMul.RISCV64.leftRegion t).base = t.reg 11 by rfl,
      left, bind.lhs, bind.memory]
  · rw [initialRight, ← show (Crypto.P256.ModMul.RISCV64.rightRegion t).base = t.reg 12 by rfl,
      right, bind.rhs, bind.memory]

theorem ChildBinding.operands {site : ProductSite} {s t : CPU} (bind : ChildBinding site s t)
    (ready : RoundReady s) : Inputs t := by
  have data := bind.values ready.geometry
  constructor
  · rw [data.table, data.inverse]; exact ready.modulo
  · rw [data.lhs, data.table]; exact ready.productReduced
  · rw [data.rhs, data.table]
    cases site
    · exact ready.productReduced
    · exact ready.baseReduced

end Crypto.P256.ModPow.RISCV64
