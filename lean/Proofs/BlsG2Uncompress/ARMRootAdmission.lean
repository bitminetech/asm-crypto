import Proofs.BlsG2Uncompress.ARMAdd
import Proofs.BlsFp2Sqrt.ARMClipped
import Proofs.BlsFp2Sqrt.ARMWhole

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion_slice)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp2Sqrt.ARM64 (inputArea outputArea constantsMember)
open Crypto.BlsFp6Neg (readFp2)

variable {base : Address} {s : State} {x : Element}

theorem rhs_valid (x : Element) : BlsG2Neg.ValidCoordinate (rhs x) := by
  let v := EthLib.Cryptography.Fp2.add (BlsFp2AddStandard.toFp2 (cubed x)) (BlsFp2AddStandard.toFp2 twist)
  exact coordinate_valid v

structure RootGeometry (origin e : State) : Prop where
  src : inputArea e = zArea origin
  dst : outputArea e = yArea origin
  scratch : BlsFp2Sqrt.ARM64.frame e = sqrtFrame origin

theorem root_geometry {origin : State} (p : RhsReady base origin s x) :
    RootGeometry origin (entered .sqrt s) := by
  have call := entered_effect .sqrt base s p.cursor.pc
  constructor
  · change (⟨(entered .sqrt s).readReg64 .x0, 96⟩ : Region) = ⟨(zArea origin).base, 96⟩
    rw [call.first, z_base, ← p.cursor.stack]; rfl
  · change (⟨(entered .sqrt s).readReg64 .x1, 96⟩ : Region) = ⟨(yArea origin).base, 96⟩
    rw [call.second, y_base, ← p.cursor.stack]; rfl
  · rw [BlsFp2Sqrt.ARM64.frame, call.stack, p.cursor.stack, workingStack,
      BitVec.sub_sub, sqrtFrame, frame, stackRegion_slice _ _ _ _ (by decide)]
    rfl

theorem root_constant (base a : Address) (hit : constantsMember (sqrtAt base) a) : literalMember base a := by
  rcases hit with e | h | i | o | m | d
  · exact ⟨.rootExponent, e⟩
  · exact ⟨.rootHalf, h⟩
  · exact ⟨.rootInverseExponent, i⟩
  · exact ⟨.rootOne, o⟩
  · exact ⟨.rootModulus, m⟩
  · exact ⟨.rootDirect, d⟩

def rootInvocation (c : Invocation base) (p : RhsReady base c.cpu s x) :
    BlsFp2Sqrt.ARM64.Invocation (sqrtAt base) := by
  let e := entered .sqrt s
  have call := entered_effect .sqrt base s p.cursor.pc
  have geo := root_geometry p
  have ctx := (LocalState.call (site := .sqrt) p.toLocalState).2
  have child (a : Address) (m : (BlsFp2Sqrt.ARM64.frame e).Contains a) : (frame c.cpu).Contains a := by
    rw [geo.scratch] at m
    exact local_inside c 0 1328 (by decide) m
  have dest (a : Address) (m : (outputArea e).Contains a) : (frame c.cpu).Contains a := by
    rw [geo.dst] at m
    exact local_inside c 1424 96 (by decide) m
  have inside (a : Address) (m : (BlsFp2Sqrt.ARM64.scope (sqrtAt base) e).exclusive a) :
      (frame c.cpu).Contains a := m.elim (dest a) (child a)
  refine {
    cpu := e
    pc := call.pc
    active := call.live.trans p.cursor.live
    alignedPC := ?_
    alignedSP := ?_
    returnAligned := by rw [call.link]; exact child_return_aligned c .sqrt
    stackAvailable := ?_
    inputAligned := by rw [geo.src, z_base]; exact stack_address_aligned c _ (by decide)
    outputAligned := by rw [geo.dst, y_base]; exact stack_address_aligned c _ (by decide)
    inputValid := geo.src.symm ▸ local_valid c 1520 96 (by decide)
    outputValid := geo.dst.symm ▸ local_valid c 1424 96 (by decide)
    codeValid := fun i => c.validCode (.sqrt i)
    constantsValid := ⟨c.validLiteral .rootExponent, c.validLiteral .rootHalf, c.validLiteral .rootInverseExponent,
      c.validLiteral .rootOne, c.validLiteral .rootModulus⟩
    exponentAligned := c.alignedLiteral .rootExponent
    halfAligned := c.alignedLiteral .rootHalf
    inverseExponentAligned := c.alignedLiteral .rootInverseExponent
    outputInput := by rw [geo.dst, geo.src]; exact local_disjoint c 1424 96 1520 96 (by decide) (by decide)
    stackInput := by rw [geo.scratch, geo.src]; exact local_disjoint c 0 1328 1520 96 (by decide) (by decide)
    stackOutput := by rw [geo.scratch, geo.dst]; exact local_disjoint c 0 1328 1424 96 (by decide) (by decide)
    codeDisjoint := fun a h ⟨i, hit⟩ => c.separated a (.inr (inside a h)) (.inr (.inl ⟨.sqrt i, hit⟩))
    constantsDisjoint := fun a h hit => c.separated a (.inr (inside a h)) (.inr (.inr (root_constant base a hit)))
    loaded := fun i => ctx.loaded (.sqrt i)
    readInput := by rw [geo.src]; exact fun a h => ctx.read a (c.readFrame a (local_inside c 1520 96 (by decide) h))
    writeOutput := fun _ a h => ctx.write a (c.writeFrame a (dest a h))
    readStack := fun a h => ctx.read a (c.readFrame a (child a h))
    writeStack := fun a h => ctx.write a (c.writeFrame a (child a h))
    readConstants := ?_
    inputCanonical := by rw [call.memory, geo.src]; exact coeffs_valid p.radicand (rhs_valid x)
    exponentValue := (congrArg BlsFpNeg.Words.value (ctx.literal_words c .rootExponent (Nat.le_refl 48))).trans
      c.constants.exponent
    halfValue := (congrArg BlsFpNeg.Words.value (ctx.literal_words c .rootHalf (Nat.le_refl 48))).trans c.constants.half
    oneValue := (congrArg BlsFpNeg.Words.value (ctx.literal_words c .rootOne (Nat.le_refl 48))).trans c.constants.rootOne
    inverseExponentValue := (congrArg BlsFpNeg.Words.value
      (ctx.literal_words c .rootInverseExponent (Nat.le_refl 48))).trans c.constants.inverseExponent
    directValid := c.validLiteral .rootDirect
    directModulus := (ctx.literal_words c .rootDirect (Nat.le_refl 48)).trans
      (c.constants.directModulus .rootDirect (by simp))
    modulusValue := (ctx.literal_words c .rootModulus (by change 48 ≤ 56; decide)).trans
      (c.constants.directModulus .rootModulus (by simp))
    inverseValue := (ctx.literal_word c .rootModulus 48 (by change 56 ≤ 56; decide)).trans
      (c.constants.mulInverse .rootModulus (by simp)) }
  · rw [sqrtAt, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, c.alignedPC]
    decide +kernel
  · change (e.sp &&& 15#64 == 0#64) = true
    rw [call.stack, p.cursor.stack, working_aligned c]
    rfl
  · rw [call.stack, p.cursor.stack, workingStack, BitVec.toNat_sub_of_le (by
      simpa only [BitVec.le_def, show (496#64).toNat = 496 from rfl] using Nat.le_trans (by decide : 496 ≤ 1824) c.stackAvailable)]
    have enough := c.stackAvailable
    change 1328 ≤ c.cpu.sp.toNat - 496
    omega
  · intro a hit
    obtain ⟨kind, member⟩ := root_constant base a hit
    exact ctx.read a (c.readLiteral kind a member)

#print axioms rootInvocation

#print axioms rhs_valid
#print axioms root_geometry
#print axioms root_constant

end Crypto.BlsG2Uncompress.ARM64
