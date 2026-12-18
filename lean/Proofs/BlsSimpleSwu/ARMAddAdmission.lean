import Proofs.BlsSimpleSwu.ARMWrite
import Proofs.BlsFp2AddStandard.ARMEqual

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.BlsFp2AddStandard.ARM64 (left right dst lane Call)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {base : Address} {s : State}

theorem add_lanes (r : Region) :
    (BlsFp2AddStandard.ARM64.lane r false).base = r.base ∧ (BlsFp2AddStandard.ARM64.lane r true).base = r.base + 48#64 := by
  simp [BlsFp2AddStandard.ARM64.lane, regionSlice, BlsFp2AddStandard.ARM64.offset]

structure AddReady (base : Address) (origin current : State) : Prop extends
    LocalState base origin current CallSite.denom.start where
  lhs : reduced (read (layout base origin) current.mem (.work 2))
  rhs : reduced (read (layout base origin) current.mem (.work 1))

structure AddGeometry (base : Address) (origin e : State) : Prop where
  a : left e = (Operand.work 2).region (layout base origin)
  b : right e = (Operand.work 1).region (layout base origin)
  out : dst e = (Operand.work 3).region (layout base origin)
  scratch : BlsFp2AddStandard.ARM64.frame e = regionSlice (frame origin) 1408 48

theorem add_geometry {origin : State} (p : AddReady base origin s) :
    AddGeometry base origin (entered .denom s) := by
  have call := entered_effect .denom base s p.cursor.pc
  constructor
  · change (⟨(entered .denom s).readReg64 .x0, 96⟩ : Region) = _
    simp only [call.first, CallSite.first, p.cursor.stack]; rfl
  · change (⟨(entered .denom s).readReg64 .x1, 96⟩ : Region) = _
    simp only [call.second, CallSite.second, p.cursor.stack]; rfl
  · change (⟨(entered .denom s).readReg64 .x2, 96⟩ : Region) = _
    simp only [call.third, CallSite.third, p.cursor.stack]; rfl
  · rw [BlsFp2AddStandard.ARM64.frame, call.stack, p.cursor.stack, workingStack,
      BitVec.sub_sub, frame, stackRegion_slice _ _ _ _ (by decide)]
    rfl

def addInvocation (c : Invocation base) (p : AddReady base c.cpu s) : Call (addAt base) := by
  let e := entered .denom s
  have call := entered_effect .denom base s p.cursor.pc
  have geo := add_geometry p
  have ctx := (LocalState.call (site := .denom) p.toLocalState).2
  have child (a : Address) (m : (BlsFp2AddStandard.ARM64.frame e).Contains a) : (frame c.cpu).Contains a :=
    local_inside c 1408 48 (by decide) (geo.scratch ▸ m)
  have dest (a : Address) (m : (dst e).Contains a) : (frame c.cpu).Contains a := by
    rw [geo.out] at m
    exact slot_inside c 3 m
  have v := layout_valid c
  have aligned : base.toNat % 4 = 0 := by have := c.alignedPC; omega
  refine {
    cpu := e
    pc := call.pc
    live := call.live.trans p.cursor.live
    wrapperLoaded := ctx.loaded (.add .wrapper)
    scalarLoaded := ctx.loaded (.add .scalar)
    alignedCode := ?_
    alignedReturn := by rw [call.link]; exact child_return_aligned c .denom
    alignedSP := ?_
    alignedLeft := by rw [geo.a]; exact operand_aligned c (.work 2)
    alignedRight := by rw [geo.b]; exact operand_aligned c (.work 1)
    alignedOut := by rw [geo.out]; exact operand_aligned c (.work 3)
    alignedPool := c.alignedLiteral .addModulus
    wrapperExtent := c.validCode (.add .wrapper)
    scalarExtent := c.validCode (.add .scalar)
    stackExtent := geo.scratch.symm ▸ local_valid c 1408 48 (by decide)
    stackNoWrap := ?_
    leftExtent := geo.a.symm ▸ Operand.valid v (.work 2)
    rightExtent := geo.b.symm ▸ Operand.valid v (.work 1)
    dstExtent := geo.out.symm ▸ Operand.valid v (.work 3)
    poolExtent := c.validLiteral .addModulus
    outputLeft := by
      rw [geo.out, geo.a]
      exact Operand.distinct v (i := 3) (a := .work 2) (by decide)
    outputRight := by
      rw [geo.out, geo.b]
      exact Operand.distinct v (i := 3) (a := .work 1) (by decide)
    outputWrapper := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inl ⟨.add .wrapper, h.2⟩))
    outputScalar := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inl ⟨.add .scalar, h.2⟩))
    outputPool := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inr ⟨.addModulus, h.2⟩))
    stackLeft := by
      rw [geo.scratch, geo.a]
      exact fun a h => Operand.apart v (.work 2) a ⟨child_inside c 48 (by decide) h.1, h.2⟩
    stackRight := by
      rw [geo.scratch, geo.b]
      exact fun a h => Operand.apart v (.work 1) a ⟨child_inside c 48 (by decide) h.1, h.2⟩
    stackDst := by
      rw [geo.scratch, geo.out]
      exact fun a h => Operand.apart v (.work 3) a ⟨child_inside c 48 (by decide) h.1, h.2⟩
    stackWrapper := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inl ⟨.add .wrapper, h.2⟩))
    stackScalar := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inl ⟨.add .scalar, h.2⟩))
    stackPool := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inr ⟨.addModulus, h.2⟩))
    readLeft := by rw [geo.a]; exact operand_read c ctx (.work 2)
    readRight := by rw [geo.b]; exact operand_read c ctx (.work 1)
    readPool := fun a h => ctx.read a (c.readLiteral .addModulus a h)
    readFrame := fun a h => ctx.read a (c.readFrame a (child a h))
    writeFrame := fun a h => ctx.write a (c.writeFrame a (child a h))
    writeOut := fun a h => ctx.write a (c.writeFrame a (dest a h))
    modulusMatches := (ctx.literal_words c .addModulus (Nat.le_refl 48)).trans
      (c.constants.directModulus .addModulus (by simp))
    canonicalLeft := ?_
    canonicalRight := ?_ }
  · rw [addAt, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, aligned]
    decide +kernel
  · change (e.sp &&& 15#64 == 0#64) = true
    rw [call.stack, p.cursor.stack, working_aligned c]
    rfl
  · rw [call.stack, p.cursor.stack, workingStack, BitVec.toNat_sub_of_le (by
      simpa only [BitVec.le_def, show (976#64).toNat = 976 from rfl] using Nat.le_trans (by decide : 976 ≤ 2432) c.stackAvailable)]
    have enough := c.stackAvailable
    change 48 ≤ c.cpu.sp.toNat - 976
    omega
  · intro hi
    cases hi
    · rw [(add_lanes _).1, geo.a, call.memory]; exact p.lhs.1
    · rw [(add_lanes _).2, geo.a, call.memory]; exact p.lhs.2
  · intro hi
    cases hi
    · rw [(add_lanes _).1, geo.b, call.memory]; exact p.rhs.1
    · rw [(add_lanes _).2, geo.b, call.memory]; exact p.rhs.2

#print axioms addInvocation

#print axioms add_lanes
#print axioms add_geometry

end Crypto.BlsSimpleSwu.ARM64
