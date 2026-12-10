import Proofs.BlsG1Uncompress.ARMLocalMemory

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)

inductive ProductSite where
  | square | cube

def ProductSite.call : ProductSite → CallSite
  | .square => .square
  | .cube => .cube

def ProductSite.left (site : ProductSite) (origin : State) : Region :=
  match site with
  | .square => xArea origin
  | .cube => rhsArea origin

def ProductSite.destination (site : ProductSite) (origin : State) : Region :=
  match site with
  | .square => rhsArea origin
  | .cube => yArea origin

def productFrame (s : State) : Region := regionSlice (frame s) 1104 32

local notation "field" => Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion
local notation "mulFrame" => Crypto.BlsFpMul.ARM64.StandardCall.stackRegion

structure ProductGeometry (site : ProductSite) (origin entry : State) : Prop where
  left : field (entry.readReg64 .x0) = site.left origin
  right : field (entry.readReg64 .x1) = xArea origin
  output : field (entry.readReg64 .x2) = site.destination origin
  frame : mulFrame entry = productFrame origin

theorem product_geometry {base : Address} {origin s : State} (site : ProductSite)
    (pc : s.pc = base + BitVec.ofNat 64 site.call.start) (stack : s.sp = workingStack origin) :
    ProductGeometry site origin (entered site.call s) := by
  have call := entered_effect site.call base s pc
  constructor
  · rw [call.first, Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion]
    cases site
    · change (⟨s.sp, 48⟩ : Region) = xArea origin
      rw [stack]
      change (⟨workingStack origin, 48⟩ : Region) = ⟨(xArea origin).base, 48⟩
      rw [x_base]
    · change (⟨s.sp + 144, 48⟩ : Region) = rhsArea origin
      rw [stack]
      change (⟨workingStack origin + 144#64, 48⟩ : Region) = ⟨(rhsArea origin).base, 48⟩
      rw [rhs_base]
  · rw [call.second, Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion]
    cases site <;>
      change (⟨s.sp, 48⟩ : Region) = ⟨(xArea origin).base, 48⟩ <;> rw [stack, x_base]
  · rw [call.third, Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion]
    cases site
    · change (⟨s.sp + 144#64, 48⟩ : Region) = rhsArea origin
      rw [stack]
      change (⟨workingStack origin + 144#64, 48⟩ : Region) = ⟨(rhsArea origin).base, 48⟩
      rw [rhs_base]
    · change (⟨s.sp + 48#64, 48⟩ : Region) = yArea origin
      rw [stack]
      change (⟨workingStack origin + 48#64, 48⟩ : Region) = ⟨(yArea origin).base, 48⟩
      rw [y_base]
  · change (⟨(entered site.call s).sp - 32#64, 32⟩ : Region) = _
    rw [call.stack, stack, workingStack, BitVec.sub_sub, productFrame, frame,
      stackRegion_slice _ _ _ _ (by decide)]
    rfl

theorem ProductSite.left_valid {base : Address} (site : ProductSite) (c : Invocation base) :
    (site.left c.cpu).Valid := by
  cases site
  · exact local_valid c 1136 48 (by decide)
  · exact local_valid c 1280 48 (by decide)

theorem ProductSite.left_inside {base : Address} (site : ProductSite) (c : Invocation base)
    {p : Address} (held : (site.left c.cpu).Contains p) : (frame c.cpu).Contains p := by
  cases site
  · exact local_inside c 1136 48 (by decide) held
  · exact local_inside c 1280 48 (by decide) held

theorem ProductSite.left_apart {base : Address} (site : ProductSite) (c : Invocation base) :
    (productFrame c.cpu).Disjoint (site.left c.cpu) := by
  cases site
  · exact local_disjoint c 1104 32 1136 48 (by decide) (by decide)
  · exact local_disjoint c 1104 32 1280 48 (by decide) (by decide)

theorem rhs_aligned {base : Address} (c : Invocation base) :
    (rhsArea c.cpu).base.toNat % 8 = 0 := by
  have bits := congrArg BitVec.toNat (working_aligned c)
  change (workingStack c.cpu).toNat &&& (2^4 - 1) = 0 at bits
  rw [Nat.and_two_pow_sub_one_eq_mod] at bits
  rw [rhs_base, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  change ((workingStack c.cpu).toNat + 144) % 8 = 0
  omega

theorem ProductSite.left_aligned {base : Address} (site : ProductSite) (c : Invocation base) :
    (site.left c.cpu).base.toNat % 8 = 0 := by
  cases site
  · exact x_aligned c
  · exact rhs_aligned c

theorem ProductSite.target {base : Address} {origin s : State} (site : ProductSite)
    (cur : Cursor base origin s site.call.start) : (entered site.call s).pc = mulAt base := by
  have pc := (entered_effect site.call base s cur.pc).pc
  cases site <;> exact pc

theorem ProductSite.destination_valid {base : Address} (site : ProductSite) (c : Invocation base) :
    (site.destination c.cpu).Valid := by
  cases site
  · exact local_valid c 1280 48 (by decide)
  · exact local_valid c 1184 48 (by decide)

theorem ProductSite.destination_inside {base : Address} (site : ProductSite) (c : Invocation base)
    {p : Address} (held : (site.destination c.cpu).Contains p) : (frame c.cpu).Contains p := by
  cases site
  · exact local_inside c 1280 48 (by decide) held
  · exact local_inside c 1184 48 (by decide) held

theorem ProductSite.destination_apart {base : Address} (site : ProductSite) (c : Invocation base) :
    (productFrame c.cpu).Disjoint (site.destination c.cpu) := by
  cases site
  · exact local_disjoint c 1104 32 1280 48 (by decide) (by decide)
  · exact local_disjoint c 1104 32 1184 48 (by decide) (by decide)

theorem ProductSite.destination_left_disjoint {base : Address} (site : ProductSite) (c : Invocation base) :
    (site.destination c.cpu).Disjoint (site.left c.cpu) := by
  cases site
  · exact fun p h => local_disjoint c 1136 48 1280 48 (by decide) (by decide) p h.symm
  · exact local_disjoint c 1184 48 1280 48 (by decide) (by decide)

theorem ProductSite.destination_right_disjoint {base : Address} (site : ProductSite) (c : Invocation base) :
    (site.destination c.cpu).Disjoint (xArea c.cpu) := by
  cases site
  · exact fun p h => local_disjoint c 1136 48 1280 48 (by decide) (by decide) p h.symm
  · exact fun p h => local_disjoint c 1136 48 1184 48 (by decide) (by decide) p h.symm

theorem ProductSite.destination_aligned {base : Address} (site : ProductSite) (c : Invocation base) :
    (site.destination c.cpu).base.toNat % 8 = 0 := by
  cases site
  · exact rhs_aligned c
  · change (yArea c.cpu).base.toNat % 8 = 0
    have bits := congrArg BitVec.toNat (working_aligned c)
    change (workingStack c.cpu).toNat &&& (2^4 - 1) = 0 at bits
    rw [Nat.and_two_pow_sub_one_eq_mod] at bits
    rw [y_base, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    change ((workingStack c.cpu).toNat + 48) % 8 = 0
    omega

end Crypto.BlsG1Uncompress.ARM64
