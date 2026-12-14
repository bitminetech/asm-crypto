import Proofs.Secp256k1ModPow.X86Memory

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)

def workArea (s : Cpu) : Region := ⟨s.regs.get .rsp - 56#64, 152⟩
def nestedStack (s : Cpu) : Region := regionSlice (workArea s) 0 56
def nestedSave (s : Cpu) : Region := regionSlice (workArea s) 0 48
def nestedLink (s : Cpu) : Region := regionSlice (workArea s) 48 8
def inputSlot (s : Cpu) : Region := regionSlice (workArea s) 56 32
def resultSlot (s : Cpu) : Region := regionSlice (workArea s) 88 32
def squareSlot (s : Cpu) : Region := regionSlice (workArea s) 120 32
def publicExponent (s : Cpu) : Region := ⟨s.regs.get .rbp, 32⟩
def constantTable (s : Cpu) : Region := ⟨s.regs.get .r12, 40⟩

def ProductSite.operandSlot (site : ProductSite) (s : Cpu) : Region :=
  if site.squares then resultSlot s else inputSlot s

theorem nested_link_base (s : Cpu) : (nestedLink s).base = s.regs.get .rsp - 8#64 := by
  change s.regs.get .rsp - 56#64 + 48#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem input_slot_base (s : Cpu) : (inputSlot s).base = s.regs.get .rsp := by
  change s.regs.get .rsp - 56#64 + 56#64 = _
  exact BitVec.sub_add_cancel ..

theorem result_slot_base (s : Cpu) : (resultSlot s).base = s.regs.get .rsp + 32#64 := by
  change s.regs.get .rsp - 56#64 + 88#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

def ProductSite.dstSlot (site : ProductSite) (s : Cpu) := if site.squares then squareSlot s else resultSlot s
def ProductSite.leftSlot (site : ProductSite) (s : Cpu) := if site.squares then resultSlot s else squareSlot s

theorem square_slot_base (s : Cpu) : (squareSlot s).base = s.regs.get .rsp + 64#64 := by
  change s.regs.get .rsp - 56#64 + 120#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem ProductSite.dst_base (site : ProductSite) (s : Cpu) :
    (site.dstSlot s).base = s.regs.get .rsp + site.dstOffset := by
  cases site
  · exact square_slot_base _
  · exact result_slot_base _

theorem ProductSite.left_base (site : ProductSite) (s : Cpu) :
    (site.leftSlot s).base = s.regs.get .rsp + site.leftOffset := by
  cases site
  · exact result_slot_base _
  · exact square_slot_base _

theorem ProductSite.operand_base (site : ProductSite) (s : Cpu) :
    (site.operandSlot s).base = s.regs.get .rsp + site.rightOffset := by
  cases site
  · exact result_slot_base _
  · simpa only [ProductSite.rightOffset, BitVec.add_zero] using input_slot_base s

structure RoundLayout (s : Cpu) : Prop where
  area : (workArea s).Valid
  exponent : (publicExponent s).Valid
  table : (constantTable s).Valid
  separateExponent : (workArea s).Disjoint (publicExponent s)
  separateTable : (workArea s).Disjoint (constantTable s)

namespace RoundLayout
variable {s : Cpu} (geo : RoundLayout s)
include geo

theorem stack_valid : (nestedStack s).Valid := regionSlice_valid _ _ _ geo.area (by change _ ≤ 152; decide)
theorem save_valid : (nestedSave s).Valid := regionSlice_valid _ _ _ geo.area (by change _ ≤ 152; decide)
theorem link_valid : (nestedLink s).Valid := regionSlice_valid _ _ _ geo.area (by change _ ≤ 152; decide)
theorem input_valid : (inputSlot s).Valid := regionSlice_valid _ _ _ geo.area (by change _ ≤ 152; decide)
theorem result_valid : (resultSlot s).Valid := regionSlice_valid _ _ _ geo.area (by change _ ≤ 152; decide)

theorem operand_valid (site : ProductSite) : (site.operandSlot s).Valid := by
  cases site
  · exact geo.result_valid
  · exact geo.input_valid

theorem stack_result : (nestedStack s).Disjoint (resultSlot s) :=
  regionSlices_disjoint _ _ _ _ _ geo.area (by decide) (by change _ ≤ 152; decide)

theorem save_result : (nestedSave s).Disjoint (resultSlot s) :=
  regionSlices_disjoint _ _ _ _ _ geo.area (by decide) (by change _ ≤ 152; decide)

theorem save_operand (site : ProductSite) : (nestedSave s).Disjoint (site.operandSlot s) := by
  cases site
  · exact geo.save_result
  · exact regionSlices_disjoint _ _ _ _ _ geo.area (by decide) (by change _ ≤ 152; decide)

theorem link_result : (nestedLink s).Disjoint (resultSlot s) :=
  regionSlices_disjoint _ _ _ _ _ geo.area (by decide) (by change _ ≤ 152; decide)

theorem link_operand (site : ProductSite) : (nestedLink s).Disjoint (site.operandSlot s) := by
  cases site
  · exact geo.link_result
  · exact regionSlices_disjoint _ _ _ _ _ geo.area (by decide) (by change _ ≤ 152; decide)

theorem stack_in (p : Val) (hit : (nestedStack s).Contains p) : (workArea s).Contains p :=
  regionSlice_inside _ _ _ geo.area (by change _ ≤ 152; decide) p hit

theorem save_in (p : Val) (hit : (nestedSave s).Contains p) : (workArea s).Contains p :=
  regionSlice_inside _ _ _ geo.area (by change _ ≤ 152; decide) p hit

theorem link_in (p : Val) (hit : (nestedLink s).Contains p) : (workArea s).Contains p :=
  regionSlice_inside _ _ _ geo.area (by change _ ≤ 152; decide) p hit

theorem square_valid : (squareSlot s).Valid :=
  regionSlice_valid _ _ _ geo.area (by change 152 ≤ 152; decide)

theorem dst_valid (site : ProductSite) : (site.dstSlot s).Valid := by
  cases site
  · exact geo.square_valid
  · exact geo.result_valid

theorem left_valid (site : ProductSite) : (site.leftSlot s).Valid := by
  cases site
  · exact geo.result_valid
  · exact geo.square_valid

theorem save_left (site : ProductSite) : (nestedSave s).Disjoint (site.leftSlot s) := by
  cases site
  · exact geo.save_result
  · exact regionSlices_disjoint _ _ _ _ _ geo.area (by decide) (by change 152 ≤ 152; decide)

theorem link_left (site : ProductSite) : (nestedLink s).Disjoint (site.leftSlot s) := by
  cases site
  · exact geo.link_result
  · exact regionSlices_disjoint _ _ _ _ _ geo.area (by decide) (by change 152 ≤ 152; decide)

theorem stack_dst (site : ProductSite) : (nestedStack s).Disjoint (site.dstSlot s) := by
  cases site
  · exact regionSlices_disjoint _ _ _ _ _ geo.area (by decide) (by change 152 ≤ 152; decide)
  · exact geo.stack_result

end RoundLayout

end Crypto.Secp256k1.ModPow.X86_64
