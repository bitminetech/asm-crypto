import Proofs.Ed25519PublicKey.RISCV64ReboundPointAdmission
import Proofs.Ed25519PublicKey.RISCV64CallerPointLoop
import Proofs.Ed25519PublicKey.CallerGeometry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (reservedStack)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct allPerm_true_iff)
open Crypto.Ed25519.PublicKey (CallerGeometry literalRegion stackAllocation linkedTwiceCoefficient)

structure CallerPointImages (s : CPU) : Prop where
  doubling : PointFieldLinkage .doubling (s.pc + 3648#64) s
  addition : PointFieldLinkage .addition (s.pc + 3136#64) s
  coefficient : PointCoefficientRead s (s.pc + 6216#64)
  value : fieldAt s (s.pc + 6216#64) = linkedTwiceCoefficient

private theorem coefficientMember {s : CPU}
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5)) (j : Fin 32) :
    (literalRegion .rvLinux s.pc .twiceCoefficient).Contains (s.pc + 6216#64 + BitVec.ofNat 64 j.val) :=
  caller_region_contains_offset _ (geometry.literalExtent .twiceCoefficient) j.val j.isLt

private theorem coefficientGap {s : CPU}
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (j : Fin 32) (offset bytes : Nat) (fit : offset + bytes ≤ 1664) :
    bytes ≤ (s.pc + 6216#64 + BitVec.ofNat 64 j.val -
      ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 offset)).toNat := by
  let p := s.pc + 6216#64 + BitVec.ofNat 64 j.val
  let stack := (s.reg 2#5 - 1664#64) + BitVec.ofNat 64 offset
  let delta := (p - stack).toNat
  change bytes ≤ delta
  by_contra! short
  have addr : stack + BitVec.ofNat 64 delta = p := address_reconstruct stack p
  have inside : (stackAllocation .rvLinux (s.reg 2#5)).Contains p := by
    rw [← addr]
    change (stackAllocation .rvLinux (s.reg 2#5)).Contains
      ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 offset + BitVec.ofNat 64 delta)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ geometry.stackValid _ (by change offset + delta < 1664; omega)
  exact geometry.literalStack .twiceCoefficient p ⟨coefficientMember geometry j, inside⟩

theorem rootStackArea {s : CPU}
    (entry : PublicKeyEntryMemory s)
    (read : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true) :
    PointByteArea s (s.reg 2#5 - 1664#64) 1664 := by
  refine ⟨entry.stackRAM, ?_, read, ?_⟩
  · rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
    have h := entry.stackAligned
    omega
  · intro j fit
    apply (allPerm_true_iff _ _ _ _).mpr
    intro k bound
    have : k = 0 := by omega
    subst k
    simpa only [BitVec.add_zero] using (allPerm_true_iff _ _ _ _).mp entry.stackWrite j fit

set_option maxRecDepth 8192 in
theorem reboundPointLoopMemory {s : CPU} {scope : Crypto.Baseline.BorrowScope}
    (entry : PublicKeyEntryMemory s) (shape : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions scope s.mem)
    (coeffOutside : ∀ j : Fin 32, ¬scope.exclusive (s.pc + 6216#64 + BitVec.ofNat 64 j.val))
    (read : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (point : CallerText pointMulInstructions (s.pc + 2752#64) 386 s) (images : CallerPointImages s) :
    PointRoundMemory (s.pc + 2752#64) ((s.reg 2#5 - 1664#64) + 864#64)
      ((s.reg 2#5 - 1664#64) + 1360#64) s := by
  let floor := s.reg 2#5 - 1664#64
  let stack := floor + 864#64
  let scalar := floor + 1360#64
  have area := rootStackArea entry read
  have dbl : s.pc + 2752#64 + 896#64 = s.pc + 3648#64 := by simp only [BitVec.add_assoc]; rfl
  have add : s.pc + 2752#64 + 384#64 = s.pc + 3136#64 := by simp only [BitVec.add_assoc]; rfl
  have coeff : s.pc + 2752#64 + 3464#64 = s.pc + 6216#64 := by simp only [BitVec.add_assoc]; rfl
  have dStack : stack - 560#64 = floor + BitVec.ofNat 64 304 := by
    simp only [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have aStack : stack - 752#64 = floor + BitVec.ofNat 64 112 := by
    simp only [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have out : stack + 128#64 = floor + BitVec.ofNat 64 992 := by simp only [stack, BitVec.add_assoc]; rfl
  have sh (j : Fin 32) :
      ((s.mem.perm (s.pc + 6216#64 + BitVec.ofNat 64 j.val)).w &&
        !(s.mem.perm (s.pc + 6216#64 + BitVec.ofNat 64 j.val)).x) = false := by
    apply Bool.eq_false_iff.mpr
    intro writable
    apply coeffOutside j
    exact rights.write _ writable
  refine ⟨point, forwardEven _ 2752 entry.pcEven (by decide),
    dbl.symm ▸ images.doubling, add.symm ▸ images.addition,
    dStack.symm ▸ area.slice 304 560 (by decide) (by decide) (by decide),
    aStack.symm ▸ area.slice 112 752 (by decide) (by decide) (by decide),
    area.slice 864 384 (by decide) (by decide) (by decide),
    (area.slice 1360 32 (by decide) (by decide) (by decide)).ram,
    (area.slice 1360 32 (by decide) (by decide) (by decide)).read,
    coeff.symm ▸ images.coefficient, coeff.symm ▸ images.value, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    rw [coeff]
    exact sh j
  · intro j
    change 752 ≤ (s.pc + 2752#64 + 3464#64 + BitVec.ofNat 64 j.val - (stack - 752#64)).toNat
    rw [coeff, aStack]
    exact coefficientGap shape j 112 752 (by decide)
  · intro j
    change 128 ≤ (s.pc + 2752#64 + 3464#64 + BitVec.ofNat 64 j.val - (stack + 128#64)).toNat
    rw [coeff, out]
    exact coefficientGap shape j 992 128 (by decide)

end Crypto.Ed25519.PublicKey.RISCV64
