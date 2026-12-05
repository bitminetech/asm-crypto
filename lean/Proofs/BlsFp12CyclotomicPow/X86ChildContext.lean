import Proofs.BlsFp12CyclotomicPow.X86Path

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Mul.X86_64 (restrict)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure ChildContext (start child : Cpu) : Prop where
  live : child.ms = none
  sp : child.regs.get .rsp = (callLink start).base
  result : child.regs.get .rdi = (resultRegion start).base
  left : child.regs.get .rsi = (resultRegion start).base
  ret : canonical (child.mem.readSize .q (callLink start).base) = true
  canonicalResult : BlsFp12Mul.isCanonical (byteView child.mem) (resultRegion start).base
  modulus : ∀ k : Constant, k ≠ .one →
    BlsFpNeg.ARM64.readWords (byteView child.mem) (constantRegion start k).base = BlsFpNeg.modulusWords
  inverse : ∀ k : Constant, k ≠ .one →
    child.mem.readSize .q ((constantRegion start k).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem child_stack_aligned {base : Val} {child : Cpu} (c : Invocation base) (h : ChildContext c.cpu child) :
    (child.regs.get .rsp).toNat % 16 = 8 := by
  rw [h.sp, call_link_addr, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.stackAligned]
  decide

theorem linkSliceValid {base : Val} (c : Invocation base) : (callLink c.cpu).Valid :=
  slice_valid _ 2360 8 c.stackValid (by change 2360 + 8 ≤ 2424; decide) (by decide)

theorem linkInside {base : Val} (c : Invocation base) (p : Val) :
    (callLink c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 2360 8 c.stackValid (by change 2360 + 8 ≤ 2424; decide) (by decide) p

theorem sqStackValid {base : Val} {child : Cpu} (c : Invocation base) (h : ChildContext c.cpu child) :
    (BlsFp12CyclotomicSquare.X86_64.stack child).Valid := by
  rw [square_stack_slice h.sp]
  exact slice_valid _ 1216 1144 c.stackValid (by change 1216 + 1144 ≤ 2424; decide) (by decide)

theorem sqStackInside {base : Val} {child : Cpu} (c : Invocation base) (h : ChildContext c.cpu child)
    (p : Val) : (BlsFp12CyclotomicSquare.X86_64.stack child).Contains p → (stack c.cpu).Contains p := by
  rw [square_stack_slice h.sp]
  exact slice_inside _ 1216 1144 c.stackValid (by change 1216 + 1144 ≤ 2424; decide) (by decide) p

theorem mulStackValid {base : Val} {child : Cpu} (c : Invocation base) (h : ChildContext c.cpu child) :
    (BlsFp12Mul.X86_64.stack child).Valid := by
  rw [multiply_stack_slice h.sp]
  exact slice_valid _ 0 2360 c.stackValid (by change 0 + 2360 ≤ 2424; decide) (by decide)

theorem mulStackInside {base : Val} {child : Cpu} (c : Invocation base) (h : ChildContext c.cpu child)
    (p : Val) : (BlsFp12Mul.X86_64.stack child).Contains p → (stack c.cpu).Contains p := by
  rw [multiply_stack_slice h.sp]
  exact slice_inside _ 0 2360 c.stackValid (by change 0 + 2360 ≤ 2424; decide) (by decide) p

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

end Crypto.BlsFp12CyclotomicPow.X86_64
