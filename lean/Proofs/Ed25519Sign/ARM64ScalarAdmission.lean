import Proofs.Ed25519Sign.ARM64ScalarGeometry
import Proofs.Ed25519ScalarMul.ARM64Ambient
import Proofs.Ed25519ScalarAdd.ARM64Ambient

namespace Crypto.Ed25519.Sign.ARM64.Scalar

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure Alignments (s : State) : Prop where
  stack : s.spAligned = true
  link : (s.readReg64 .lr).toNat % 4 = 0
  left : (s.readReg64 .x0).toNat % 8 = 0
  right : (s.readReg64 .x1).toNat % 8 = 0
  modulus : (s.readReg64 .x2).toNat % 8 = 0
  result : (s.readReg64 .x3).toNat % 8 = 0

theorem alignments {slot : Slot} {base root signature s entry}
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (sp : s.sp = root - 576#64) (modulus : s.readReg64 .x21 = base + 5912#64)
    (destination : s.readReg64 .x20 = signature)
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (stack : HashStack root entry.mem) (output : Destination root base signature entry.mem)
    (alignedBase : base.toNat % 8 = 0) : Alignments entry := by
  obtain ⟨_, stackPtr, _, l, r, m, o, link⟩ := setup slot base signature s entry pc modulus destination projection
  have stackBits : entry.sp &&& 15#64 = 0#64 := by
    rw [stackPtr, sp]
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 576 (by have := stack.space; omega) (by decide) stack.aligned
  have sMod : s.sp.toNat % 8 = 0 := by
    have h := congrArg BitVec.toNat stackBits
    rw [BitVec.toNat_and, stackPtr] at h
    change s.sp.toNat &&& (2^4 - 1) = 0 at h
    rw [Nat.and_two_pow_sub_one_eq_mod] at h
    omega
  have mod8 (a b : Word) (x : a.toNat % 8 = 0) (y : b.toNat % 8 = 0) : (a+b).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, x, y]
  refine ⟨beq_iff_eq.mpr stackBits, ?_, ?_, ?_, ?_, ?_⟩
  · rw [link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod]
    have mod : base.toNat % 4 = 0 := by omega
    rw [mod]
    cases slot <;> decide
  · rw [l]
    exact mod8 _ _ sMod (by cases slot <;> decide)
  · rw [r]
    cases slot
    · exact mod8 _ _ sMod (by decide)
    · exact mod8 _ _ (mod8 _ _ alignedBase (by decide)) (by decide)
    · exact mod8 _ _ sMod (by decide)
  · rw [m]
    exact mod8 _ _ alignedBase (by decide)
  · rw [o]
    cases slot
    · exact mod8 _ _ sMod (by decide)
    · exact mod8 _ _ sMod (by decide)
    · exact mod8 _ _ output.aligned (by decide)

inductive Product
  | challenge
  | unscale

def Product.slot : Product → Slot
  | .challenge => .multiply
  | .unscale => .unscale

abbrev mulBase (base : Word) := base + 1280#64
abbrev addBase (base : Word) := base + 2176#64

open Crypto.Ed25519 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def admitMul (kind : Product) (base root signature : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart kind.slot.stage))
    (sp : s.sp = root - 576#64) (live : s.status = .Running)
    (modulus : s.readReg64 .x21 = base + 5912#64) (destination : s.readReg64 .x20 = signature)
    (projection : CPUProjection entry = CPUProjection (childEntry kind.slot.stage s))
    (stack : HashStack root entry.mem) (output : Destination root base signature entry.mem)
    (images : Reduce.Images base root entry.mem) (alignedBase : base.toNat % 8 = 0)
    (challengeBound : kind = .challenge →
      (readLimbs entry.mem (s.sp + 288#64)).value < ScalarAdd.order) :
    ScalarMul.ARM64.Standard.Invocation (mulBase base) := by
  have args := setup kind.slot base signature s entry pc modulus destination projection
  have regions := regions kind.slot base root signature s entry pc sp modulus destination projection
  have g := geometry (slot := kind.slot) stack images output
  have a := alignments pc sp modulus destination projection stack output alignedBase
  have p := pool_values images
  have baseEq : kind.slot.childBase base = mulBase base := by cases kind <;> rfl
  have textEq : textArea kind.slot base = ScalarMul.ARM64.Standard.programRegion (mulBase base) := by
    cases kind <;> rfl
  refine {
    cpu := entry, pc := args.1.trans baseEq, live := args.2.2.1.trans live,
    codeLoaded := ?_,
    codeValid := Eq.mp (congrArg Region.Valid (textRegion_eq base .multiply (by intro h; cases h))) (images.fits .multiply),
    alignedStack := a.stack, alignedReturn := a.link, resultAligned := a.result,
    leftAligned := a.left, rightAligned := a.right, modulusAligned := a.modulus,
    left := ⟨Eq.mp (congrArg Region.Valid regions.1.symm) g.left.valid, fun q h => g.left.read q (regions.1 ▸ h)⟩,
    right := ⟨Eq.mp (congrArg Region.Valid regions.2.1.symm) g.right.valid, fun q h => g.right.read q (regions.2.1 ▸ h)⟩,
    constants := ⟨Eq.mp (congrArg Region.Valid regions.2.2.1.symm) g.modulus.valid, fun q h => g.modulus.read q (regions.2.2.1 ▸ h)⟩,
    resultValid := Eq.mp (congrArg Region.Valid regions.2.2.2.symm) g.output,
    resultLeft := fun q h => g.leftSeparate q ⟨regions.2.2.2 ▸ h.1, regions.1 ▸ h.2⟩,
    resultRight := fun q h => g.rightSeparate q ⟨regions.2.2.2 ▸ h.1, regions.2.1 ▸ h.2⟩,
    resultConstants := fun q h => g.modulusSeparate q ⟨regions.2.2.2 ▸ h.1, regions.2.2.1 ▸ h.2⟩,
    resultCode := fun q h => g.textSeparate q ⟨regions.2.2.2 ▸ h.1, textEq.symm ▸ h.2⟩,
    writable := fun q h => g.write q (regions.2.2.2 ▸ h),
    inverseValid := ?_, rightBound := ?_ }
  · have h := images.text .multiply
    change (ScalarMul.ARM64.program (base + 1040#64 + 240#64)).CodeLoaded entry.mem at h
    rw [BitVec.add_assoc] at h
    exact h
  · rw [args.2.2.2.2.2.1]
    exact p.2.1
  · rw [args.2.2.2.2.1, args.2.2.2.2.2.1, p.1]
    cases kind
    · exact challengeBound rfl
    · change (readLimbs entry.mem (base + 5912#64 + 72#64)).value < _
      rw [p.2.2]
      exact Nat.mod_lt _ (by decide +kernel)

open Crypto.Ed25519 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
def admitAdd (base root signature : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart Slot.add.stage))
    (sp : s.sp = root - 576#64) (live : s.status = .Running)
    (modulus : s.readReg64 .x21 = base + 5912#64) (destination : s.readReg64 .x20 = signature)
    (projection : CPUProjection entry = CPUProjection (childEntry Slot.add.stage s))
    (stack : HashStack root entry.mem) (output : Destination root base signature entry.mem)
    (images : Reduce.Images base root entry.mem) (alignedBase : base.toNat % 8 = 0)
    (leftBound : (readLimbs entry.mem (s.sp + 256#64)).value < ScalarAdd.order)
    (rightBound : (readLimbs entry.mem (s.sp + 128#64)).value < ScalarAdd.order) :
    ScalarAdd.ARM64.Standard.Invocation 136 (addBase base) := by
  have args := setup .add base signature s entry pc modulus destination projection
  have regions := regions .add base root signature s entry pc sp modulus destination projection
  have g := geometry (slot := .add) stack images output
  have a := alignments pc sp modulus destination projection stack output alignedBase
  have p := pool_values images
  refine {
    cpu := entry, pc := args.1, live := args.2.2.1.trans live,
    codeLoaded := ?_,
    codeValid := Eq.mp (congrArg Region.Valid (textRegion_eq base .addition (by intro h; cases h))) (images.fits .addition),
    alignedStack := a.stack, alignedReturn := a.link, resultAligned := a.result,
    leftAligned := a.left, rightAligned := a.right, modulusAligned := a.modulus, modulusEnough := by decide,
    left := ⟨Eq.mp (congrArg Region.Valid regions.1.symm) g.left.valid, fun q h => g.left.read q (regions.1 ▸ h)⟩,
    right := ⟨Eq.mp (congrArg Region.Valid regions.2.1.symm) g.right.valid, fun q h => g.right.read q (regions.2.1 ▸ h)⟩,
    modulus := ⟨Eq.mp (congrArg Region.Valid regions.2.2.1.symm) g.modulus.valid, fun q h => g.modulus.read q (regions.2.2.1 ▸ h)⟩,
    resultValid := Eq.mp (congrArg Region.Valid regions.2.2.2.symm) g.output,
    resultLeft := fun q h => g.leftSeparate q ⟨regions.2.2.2 ▸ h.1, regions.1 ▸ h.2⟩,
    resultRight := fun q h => g.rightSeparate q ⟨regions.2.2.2 ▸ h.1, regions.2.1 ▸ h.2⟩,
    resultModulus := fun q h => g.modulusSeparate q ⟨regions.2.2.2 ▸ h.1, regions.2.2.1 ▸ h.2⟩,
    resultCode := fun q h => g.textSeparate q ⟨regions.2.2.2 ▸ h.1, h.2⟩,
    writable := fun q h => g.write q (regions.2.2.2 ▸ h), leftBound := ?_, rightBound := ?_ }
  · have h := images.text .addition
    change (ScalarAdd.ARM64.program (base + 1040#64 + 1136#64)).CodeLoaded entry.mem at h
    rw [BitVec.add_assoc] at h
    exact h
  · rw [args.2.2.2.1, args.2.2.2.2.2.1]
    change (readLimbs entry.mem (s.sp + 256#64)).value < (readLimbs entry.mem (base + 5912#64)).value
    rwa [p.1]
  · rw [args.2.2.2.2.1, args.2.2.2.2.2.1]
    change (readLimbs entry.mem (s.sp + 128#64)).value < (readLimbs entry.mem (base + 5912#64)).value
    rwa [p.1]

#print axioms admitMul
#print axioms admitAdd

end Crypto.Ed25519.Sign.ARM64.Scalar
