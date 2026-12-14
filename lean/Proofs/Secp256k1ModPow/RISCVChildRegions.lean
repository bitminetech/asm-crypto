import Proofs.Ed25519ScalarMul.RISCV64Serial
import Proofs.Secp256k1ModPow.RISCVCopies
import Proofs.P256ModMul.RISCVInvocation
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Ed25519.ScalarMul.RISCV64 (reordered reorder_effect reorder_memory)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.RISCV64 (Footprints savedStack load_limbs_outside read_outside_stack Inputs
  initialModulus initialInverse initialLeft initialRight)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def workArea (s : CPU) : Region := ⟨s.reg 2 - 32#64, 128⟩
def nestedStack (s : CPU) : Region := regionSlice (workArea s) 0 32
def inputSlot (s : CPU) : Region := regionSlice (workArea s) 32 32
def resultSlot (s : CPU) : Region := regionSlice (workArea s) 64 32
def squareSlot (s : CPU) : Region := regionSlice (workArea s) 96 32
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

def ProductSite.dstSlot (site : ProductSite) (s : CPU) := if site.isSquare then squareSlot s else resultSlot s
def ProductSite.leftSlot (site : ProductSite) (s : CPU) := if site.isSquare then resultSlot s else squareSlot s

theorem square_slot_base (s : CPU) : (squareSlot s).base = s.reg 2 + 64#64 := by
  change s.reg 2 - 32#64 + 96#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem ProductSite.dst_base (site : ProductSite) (s : CPU) :
    (site.dstSlot s).base = s.reg 2 + site.dstOffset := by
  cases site
  · exact square_slot_base _
  · exact result_slot_base _

theorem ProductSite.left_base (site : ProductSite) (s : CPU) :
    (site.leftSlot s).base = s.reg 2 + site.leftOffset := by
  cases site
  · exact result_slot_base _
  · exact square_slot_base _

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

theorem spill_valid : (nestedStack s).Valid := regionSlice_valid _ _ _ geo.stack (by change 32 ≤ 128; decide)
theorem left_valid : (inputSlot s).Valid := regionSlice_valid _ _ _ geo.stack (by change 64 ≤ 128; decide)
theorem result_valid : (resultSlot s).Valid := regionSlice_valid _ _ _ geo.stack (by change 96 ≤ 128; decide)

theorem other_valid (site : ProductSite) : (site.operandSlot s).Valid := by
  cases site
  · exact geo.result_valid
  · exact geo.left_valid

theorem spill_separate : (nestedStack s).Disjoint (resultSlot s) :=
  regionSlices_disjoint _ _ _ _ _ geo.stack (by decide) (by change 96 ≤ 128; decide)

theorem spill_operand (site : ProductSite) : (nestedStack s).Disjoint (site.operandSlot s) := by
  cases site
  · exact geo.spill_separate
  · exact regionSlices_disjoint _ _ _ _ _ geo.stack (by decide) (by change 64 ≤ 128; decide)

theorem spill_table : (nestedStack s).Disjoint (tableRegion s) :=
  disjoint_subsets geo.separateTable
    (regionSlice_inside _ _ _ geo.stack (by change 32 ≤ 128; decide)) (fun _ h => h)

theorem square_valid : (squareSlot s).Valid :=
  regionSlice_valid _ _ _ geo.stack (by change 128 ≤ 128; decide)

theorem spill_square : (nestedStack s).Disjoint (squareSlot s) :=
  regionSlices_disjoint _ _ _ _ _ geo.stack (by decide) (by change 128 ≤ 128; decide)

theorem dst_valid (site : ProductSite) : (site.dstSlot s).Valid := by
  cases site
  · exact geo.square_valid
  · exact geo.result_valid

end RoundLayout

structure ChildBinding (site : ProductSite) (s t : CPU) : Prop where
  stack : Crypto.P256.ModMul.RISCV64.stackRegion t = nestedStack s
  destination : Crypto.P256.ModMul.RISCV64.resultRegion t = site.dstSlot s
  lhs : Crypto.P256.ModMul.RISCV64.leftRegion t = site.leftSlot s
  rhs : Crypto.P256.ModMul.RISCV64.rightRegion t = site.operandSlot s
  table : Crypto.P256.ModMul.RISCV64.constantRegion t = tableRegion s
  memory : t.mem = s.mem

theorem ProductSite.child_binding (site : ProductSite) {s : CPU} {base : Addr}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) : ChildBinding site s (reordered (site.callee s)) := by
  obtain ⟨_, _, stack, dst, lhs, rhs, table, mem⟩ := site.enters s base pc
  constructor
  · simp (config := {decide := true}) only [Crypto.P256.ModMul.RISCV64.stackRegion,
      savedStack, reorder_effect, stack, nestedStack, regionSlice, workArea, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      if_false]
  · have d : (reordered (site.callee s)).reg 10 = (site.dstSlot s).base := by
      rw [reorder_effect, site.dst_base]; exact dst
    cases site <;> exact congrArg (fun p => Region.mk p 32) d
  · have l : (reordered (site.callee s)).reg 11 = (site.leftSlot s).base := by
      rw [reorder_effect, site.left_base]; exact lhs
    cases site <;> exact congrArg (fun p => Region.mk p 32) l
  · have r : (reordered (site.callee s)).reg 12 = (site.operandSlot s).base := by
      rw [reorder_effect, site.operand_base]; exact rhs
    cases site <;> exact congrArg (fun p => Region.mk p 32) r
  · have m : (reordered (site.callee s)).reg 13 = s.reg 19 := by rw [reorder_effect]; exact table
    exact congrArg (fun p => Region.mk p 40) m
  · exact (reorder_memory _).trans mem

theorem ChildBinding.footprints {site : ProductSite} {s t : CPU} (binding : ChildBinding site s t)
    (geo : RoundLayout s) : Footprints t := by
  rcases binding with ⟨stack, result, a, b, table, _⟩
  constructor
  · rw [stack]; exact geo.spill_valid
  · rw [result]; exact geo.dst_valid site
  · rw [a]
    cases site
    · exact geo.result_valid
    · exact geo.square_valid
  · rw [b]; exact geo.other_valid site
  · rw [table]; exact geo.table
  · rw [stack, result]
    cases site
    · exact geo.spill_square
    · exact geo.spill_separate
  · rw [stack, a]
    cases site
    · exact geo.spill_separate
    · exact geo.spill_square
  · rw [stack, b]; exact geo.spill_operand site
  · rw [stack, table]; exact geo.spill_table

structure ChildValues (site : ProductSite) (s t : CPU) : Prop where
  table : initialModulus t = modulus s
  inverse : initialInverse t = inverse s
  lhs : initialLeft t = (readLimbs s.mem (site.leftSlot s).base).value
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
  · rw [data.rhs, data.table]
    cases site
    · exact ready.productReduced
    · exact ready.baseReduced

end Crypto.Secp256k1.ModPow.RISCV64
