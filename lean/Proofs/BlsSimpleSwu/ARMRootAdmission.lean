import Proofs.BlsSimpleSwu.ARMNegValue
import Proofs.BlsFp2Sqrt.ARMClipped
import Proofs.BlsFp2Sqrt.ARMWhole

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion_slice)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp2Sqrt.ARM64 (inputArea outputArea constantsMember)
open Crypto.BlsFp6Neg (readFp2)


variable {base : Address} {s : State} {second : Bool}

def rootSite (second : Bool) : CallSite := if second then .rootTwo else .rootOne

structure RootReady (base : Address) (origin current : State) (second : Bool) : Prop extends
    LocalState base origin current (rootSite second).start where
  canonical : BlsFp6Mul.reduced (read (layout base origin) current.mem (.work 4))

structure RootGeometry (base : Address) (origin e : State) : Prop where
  src : inputArea e = (Operand.work 4).region (layout base origin)
  dst : outputArea e = (Operand.work 6).region (layout base origin)
  scratch : BlsFp2Sqrt.ARM64.frame e = childArea origin 1328

theorem root_geometry {origin : State} (p : RootReady base origin s second) :
    RootGeometry base origin (entered (rootSite second) s) := by
  let e := entered (rootSite second) s
  have call := entered_effect (rootSite second) base s p.cursor.pc
  constructor
  · change Region.mk (e.readReg64 .x0) 96 = _
    rw [call.first]
    cases second <;> simp [rootSite,CallSite.first,p.cursor.stack,Operand.region,layout,Layout.workArea,HMACSHA256.regionSlice]
  · change Region.mk (e.readReg64 .x1) 96 = _
    rw [call.second]
    cases second <;> simp [rootSite,CallSite.second,p.cursor.stack,Operand.region,layout,Layout.workArea,HMACSHA256.regionSlice]
  · change Region.mk (e.sp - 1328#64) 1328 = _
    rw [call.stack,p.cursor.stack,← child_base origin _ (by decide : 1328 ≤ 1456)]
    rfl

theorem root_constant (base a : Address) (hit : constantsMember (sqrtAt base) a) : literalMember base a := by
  rcases hit with e | h | i | o | m | d
  · exact ⟨.rootExponent, e⟩
  · exact ⟨.rootHalf, h⟩
  · exact ⟨.rootInverseExponent, i⟩
  · exact ⟨.rootOne, o⟩
  · exact ⟨.rootModulus, m⟩
  · exact ⟨.rootDirect, d⟩

def rootInvocation (c : Invocation base) (p : RootReady base c.cpu s second) :
    BlsFp2Sqrt.ARM64.Invocation (sqrtAt base) := by
  let e := entered (rootSite second) s
  have call := entered_effect (rootSite second) base s p.cursor.pc
  have geo := root_geometry p
  have ctx := (LocalState.call (site := rootSite second) p.toLocalState).2
  have child (a : Address) (m : (BlsFp2Sqrt.ARM64.frame e).Contains a) : (frame c.cpu).Contains a := by
    rw [geo.scratch] at m
    exact local_inside c 128 1328 (by decide) m
  have dest (a : Address) (m : (outputArea e).Contains a) : (frame c.cpu).Contains a := by
    rw [geo.dst] at m
    exact slot_inside c 6 m
  have inside (a : Address) (m : (BlsFp2Sqrt.ARM64.scope (sqrtAt base) e).exclusive a) :
      (frame c.cpu).Contains a := m.elim (dest a) (child a)
  refine {
    cpu := e
    pc := by rw [call.pc]; cases second <;> rfl
    active := call.live.trans p.cursor.live
    alignedPC := ?_
    alignedSP := ?_
    returnAligned := by rw [call.link]; exact child_return_aligned c (rootSite second)
    stackAvailable := ?_
    inputAligned := by rw [geo.src]; exact operand_aligned c (.work 4)
    outputAligned := by rw [geo.dst]; exact operand_aligned c (.work 6)
    inputValid := geo.src.symm ▸ Operand.valid (layout_valid c) (.work 4)
    outputValid := geo.dst.symm ▸ Operand.valid (layout_valid c) (.work 6)
    codeValid := fun i => c.validCode (.sqrt i)
    constantsValid := ⟨c.validLiteral .rootExponent, c.validLiteral .rootHalf, c.validLiteral .rootInverseExponent,
      c.validLiteral .rootOne, c.validLiteral .rootModulus⟩
    exponentAligned := c.alignedLiteral .rootExponent
    halfAligned := c.alignedLiteral .rootHalf
    inverseExponentAligned := c.alignedLiteral .rootInverseExponent
    outputInput := by rw [geo.dst, geo.src]; exact Operand.distinct (layout_valid c) (i := 6) (a := .work 4) (by decide)
    stackInput := by rw [geo.scratch, geo.src]; exact fun a h => Operand.apart (layout_valid c) (.work 4) a ⟨child_inside c 1328 (by decide) h.1,h.2⟩
    stackOutput := by rw [geo.scratch, geo.dst]; exact fun a h => Operand.apart (layout_valid c) (.work 6) a ⟨child_inside c 1328 (by decide) h.1,h.2⟩
    codeDisjoint := fun a h ⟨i, hit⟩ => c.separated a (.inr (inside a h)) (.inr (.inl ⟨.sqrt i, hit⟩))
    constantsDisjoint := fun a h hit => c.separated a (.inr (inside a h)) (.inr (.inr (root_constant base a hit)))
    loaded := fun i => ctx.loaded (.sqrt i)
    readInput := by rw [geo.src]; exact fun a h => ctx.read a (c.readFrame a (slot_inside c 4 h))
    writeOutput := fun _ a h => ctx.write a (c.writeFrame a (dest a h))
    readStack := fun a h => ctx.read a (c.readFrame a (child a h))
    writeStack := fun a h => ctx.write a (c.writeFrame a (child a h))
    readConstants := ?_
    inputCanonical := by rw [call.memory, geo.src]; exact p.canonical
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
  · rw [sqrtAt, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, show base.toNat % 4 = 0 by have := c.alignedPC; omega]
    decide +kernel
  · change (e.sp &&& 15#64 == 0#64) = true
    rw [call.stack, p.cursor.stack, working_aligned c]
    rfl
  · rw [call.stack, p.cursor.stack, workingStack, BitVec.toNat_sub_of_le (by
      simpa only [BitVec.le_def, show (976#64).toNat = 976 from rfl] using Nat.le_trans (by decide : 976 ≤ 2432) c.stackAvailable)]
    have enough := c.stackAvailable
    change 1328 ≤ c.cpu.sp.toNat - 976
    omega
  · intro a hit
    obtain ⟨kind, member⟩ := root_constant base a hit
    exact ctx.read a (c.readLiteral kind a member)

#print axioms rootInvocation

#print axioms root_geometry
#print axioms root_constant

end Crypto.BlsSimpleSwu.ARM64
