import Proofs.BlsFp12CyclotomicPow.X86Path

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Mul.X86_64 (restrict)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure ChildContext (start child : Cpu) : Prop where
  live : child.ms = none
  sp : child.regs.get .rsp = (callLink start).base
  ret : canonical (child.mem.readSize .q (callLink start).base) = true
theorem child_stack_aligned {base : Val} {child : Cpu} (c : Invocation base) (h : ChildContext c.cpu child) :
    (child.regs.get .rsp).toNat % 16 = 8 := by
  rw [h.sp, call_link_addr, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.stackAligned]
  decide

theorem linkSliceValid {base : Val} (c : Invocation base) : (callLink c.cpu).Valid :=
  slice_valid _ 2920 8 c.stackValid (by change 2920 + 8 ≤ 3560; decide) (by decide)

theorem linkInside {base : Val} (c : Invocation base) (p : Val) :
    (callLink c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 2920 8 c.stackValid (by change 2920 + 8 ≤ 3560; decide) (by decide) p

theorem sqStackValid {base : Val} {child : Cpu} (c : Invocation base) (h : ChildContext c.cpu child) :
    (BlsFp12CyclotomicSquareStandard.X86_64.frame child).Valid := by
  rw [square_stack_slice h.sp]
  exact slice_valid _ 1216 1704 c.stackValid (by change 1216 + 1704 ≤ 3560; decide) (by decide)

theorem sqStackInside {base : Val} {child : Cpu} (c : Invocation base) (h : ChildContext c.cpu child)
    (p : Val) : (BlsFp12CyclotomicSquareStandard.X86_64.frame child).Contains p → (stack c.cpu).Contains p := by
  rw [square_stack_slice h.sp]
  exact slice_inside _ 1216 1704 c.stackValid (by change 1216 + 1704 ≤ 3560; decide) (by decide) p

theorem mulStackValid {base : Val} {child : Cpu} (c : Invocation base) (h : ChildContext c.cpu child) :
    (BlsFp12MulStandard.X86_64.frame child).Valid := by
  rw [multiply_stack_slice h.sp]
  exact slice_valid _ 0 2920 c.stackValid (by change 0 + 2920 ≤ 3560; decide) (by decide)

theorem mulStackInside {base : Val} {child : Cpu} (c : Invocation base) (h : ChildContext c.cpu child)
    (p : Val) : (BlsFp12MulStandard.X86_64.frame child).Contains p → (stack c.cpu).Contains p := by
  rw [multiply_stack_slice h.sp]
  exact slice_inside _ 0 2920 c.stackValid (by change 0 + 2920 ≤ 3560; decide) (by decide) p

theorem read_restricted {a : Authority} {scope : BorrowScope} {r : Region}
    (grant : Read r a) (held : ∀ p, r.Contains p → scope.protected p) :
    Read r (restrict a scope) := by
  intro p inside
  exact ⟨(grant p inside).1, (grant p inside).2, held p inside⟩

theorem write_restricted {a : Authority} {scope : BorrowScope} {r : Region}
    (grant : Write r a) (held : ∀ p, r.Contains p → scope.exclusive p) :
    Write r (restrict a scope) := by
  intro p inside
  exact ⟨(grant p inside).1, (grant p inside).2, held p inside⟩

theorem code_restricted {a : Authority} {scope : BorrowScope} {image : List (Array UInt8)} {addr : Val}
    (grant : Crypto.X86_64.Linked.CodeAuthority image addr a)
    (valid : (Region.mk addr (byteLength image)).Valid)
    (held : ∀ p, (Region.mk addr (byteLength image)).Contains p → scope.protected p) :
    Crypto.Poly1305.X86_64.CodeAuthority image addr (restrict a scope) := by
  refine ⟨?_, fun p hx hw => grant.separate p hx.1 hw.1⟩
  intro j inside
  have hit := caller_region_contains_offset (Region.mk addr (byteLength image)) valid j inside
  exact ⟨(grant.code j inside).1, (grant.code j inside).2, held _ hit⟩


theorem scratch_addr (s : Cpu) : (scratch s).base = s.regs.get .rsp - 632#64 := by
  change s.regs.get .rsp - 3560#64 + 2928#64 = _
  bv_omega

theorem scratch_valid {base : Val} (c : Invocation base) : (scratch c.cpu).Valid :=
  slice_valid _ 2928 576 c.stackValid (by change _ ≤ 3560; decide) (by decide)

theorem scratch_inside {base : Val} (c : Invocation base) (p : Val) :
    (scratch c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 2928 576 c.stackValid (by change _ ≤ 3560; decide) (by decide) p

theorem scratch_aligned {base : Val} (c : Invocation base) : (scratch c.cpu).base.toNat % 8 = 0 := by
  rw [scratch_addr, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod]
  have a := c.stackAligned
  rw [show (c.cpu.regs.get .rsp).toNat % 8 = 0 by omega]
  decide

theorem child_available {base : Val} {child : Cpu} (c : Invocation base) (h : ChildContext c.cpu child) :
    2920 ≤ (child.regs.get .rsp).toNat := by
  rw [h.sp, call_link_addr, BitVec.toNat_sub]
  have room := c.stackAvailable
  have small := (c.cpu.regs.get .rsp).isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

end Crypto.BlsFp12CyclotomicPow.X86_64
