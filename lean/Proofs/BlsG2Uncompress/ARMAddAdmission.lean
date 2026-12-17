import Proofs.BlsG2Uncompress.ARMCube
import Proofs.BlsFp2AddStandard.ARMEqual

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.BlsFp2AddStandard.ARM64 (left right dst lane Call)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {base : Address} {s : State} {x : Element}

theorem add_lanes (r : Region) :
    (BlsFp2AddStandard.ARM64.lane r false).base = r.base ∧ (BlsFp2AddStandard.ARM64.lane r true).base = r.base + 48#64 := by
  simp [BlsFp2AddStandard.ARM64.lane, regionSlice, BlsFp2AddStandard.ARM64.offset]

structure AddGeometry (base : Address) (origin e : State) : Prop where
  a : left e = rhsArea origin
  b : right e = literalArea base .twist
  out : dst e = zArea origin
  scratch : BlsFp2AddStandard.ARM64.frame e = regionSlice (frame origin) 1280 48

theorem add_geometry {origin : State} (p : Cubed base origin s x) :
    AddGeometry base origin (entered .add s) := by
  have call := entered_effect .add base s p.cursor.pc
  constructor
  · change (⟨(entered .add s).readReg64 .x0, 96⟩ : Region) = ⟨(rhsArea origin).base, 96⟩
    rw [call.first, rhs_base, ← p.cursor.stack]; rfl
  · change (⟨(entered .add s).readReg64 .x1, 96⟩ : Region) = _
    rw [call.second]
    change (⟨s.pc + BitVec.ofNat 64 (arm64TwistDelta - 0x1b4), 96⟩ : Region) = _
    rw [p.cursor.pc, BitVec.add_assoc]
    rfl
  · change (⟨(entered .add s).readReg64 .x2, 96⟩ : Region) = ⟨(zArea origin).base, 96⟩
    rw [call.third, z_base, ← p.cursor.stack]; rfl
  · rw [BlsFp2AddStandard.ARM64.frame, call.stack, p.cursor.stack, workingStack,
      BitVec.sub_sub, frame, stackRegion_slice _ _ _ _ (by decide)]
    rfl

theorem twist_at (c : Invocation base) (ctx : Context base c.cpu s) :
    (readFp2 s.mem (literalArea base .twist).base).bytes = twist := by
  have eq : readFp2 s.mem (literalArea base .twist).base =
      readFp2 c.cpu.mem (literalArea base .twist).base :=
    read_pair_same (c.validLiteral .twist) (fun a hit => ctx.keepsLiteral a ⟨.twist, hit⟩)
  rw [eq, c.constants.twistValue]

def addInvocation (c : Invocation base) (p : Cubed base c.cpu s x) : Call (addAt base) := by
  let e := entered .add s
  have call := entered_effect .add base s p.cursor.pc
  have geo := add_geometry p
  have ctx := (LocalState.call (site := .add) p.toLocalState).2
  have child (a : Address) (m : (BlsFp2AddStandard.ARM64.frame e).Contains a) : (frame c.cpu).Contains a :=
    local_inside c 1280 48 (by decide) (geo.scratch ▸ m)
  have dest (a : Address) (m : (dst e).Contains a) : (frame c.cpu).Contains a := by
    rw [geo.out] at m
    exact local_inside c 1520 96 (by decide) m
  have ca := coeffs_valid p.cube (cubed_valid x)
  have cb := coeffs_valid (twist_at c ctx) (by rw [twist_eq]; exact coordinate_valid _)
  refine {
    cpu := e
    pc := call.pc
    live := call.live.trans p.cursor.live
    wrapperLoaded := ctx.loaded (.add .wrapper)
    scalarLoaded := ctx.loaded (.add .scalar)
    alignedCode := ?_
    alignedReturn := by rw [call.link]; exact child_return_aligned c .add
    alignedSP := ?_
    alignedLeft := by rw [geo.a, rhs_base]; exact stack_address_aligned c _ (by decide)
    alignedRight := by rw [geo.b]; exact c.alignedLiteral .twist
    alignedOut := by rw [geo.out, z_base]; exact stack_address_aligned c _ (by decide)
    alignedPool := c.alignedLiteral .addModulus
    wrapperExtent := c.validCode (.add .wrapper)
    scalarExtent := c.validCode (.add .scalar)
    stackExtent := geo.scratch.symm ▸ local_valid c 1280 48 (by decide)
    stackNoWrap := ?_
    leftExtent := geo.a.symm ▸ local_valid c 1616 96 (by decide)
    rightExtent := geo.b.symm ▸ c.validLiteral .twist
    dstExtent := geo.out.symm ▸ local_valid c 1520 96 (by decide)
    poolExtent := c.validLiteral .addModulus
    outputLeft := by rw [geo.out, geo.a]; exact local_disjoint c 1520 96 1616 96 (by decide) (by decide)
    outputRight := by rw [geo.b]; exact fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inr ⟨.twist, h.2⟩))
    outputWrapper := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inl ⟨.add .wrapper, h.2⟩))
    outputScalar := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inl ⟨.add .scalar, h.2⟩))
    outputPool := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inr ⟨.addModulus, h.2⟩))
    stackLeft := by rw [geo.scratch, geo.a]; exact local_disjoint c 1280 48 1616 96 (by decide) (by decide)
    stackRight := by rw [geo.b]; exact fun a h => c.separated a (.inr (child a h.1)) (.inr (.inr ⟨.twist, h.2⟩))
    stackDst := by rw [geo.scratch, geo.out]; exact local_disjoint c 1280 48 1520 96 (by decide) (by decide)
    stackWrapper := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inl ⟨.add .wrapper, h.2⟩))
    stackScalar := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inl ⟨.add .scalar, h.2⟩))
    stackPool := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inr ⟨.addModulus, h.2⟩))
    readLeft := by rw [geo.a]; exact fun a h => ctx.read a (c.readFrame a (local_inside c 1616 96 (by decide) h))
    readRight := by rw [geo.b]; exact fun a h => ctx.read a (c.readLiteral .twist a h)
    readPool := fun a h => ctx.read a (c.readLiteral .addModulus a h)
    readFrame := fun a h => ctx.read a (c.readFrame a (child a h))
    writeFrame := fun a h => ctx.write a (c.writeFrame a (child a h))
    writeOut := fun a h => ctx.write a (c.writeFrame a (dest a h))
    modulusMatches := (ctx.literal_words c .addModulus (Nat.le_refl 48)).trans
      (c.constants.directModulus .addModulus (by simp))
    canonicalLeft := ?_
    canonicalRight := ?_ }
  · rw [addAt, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, c.alignedPC]
    decide +kernel
  · change (e.sp &&& 15#64 == 0#64) = true
    rw [call.stack, p.cursor.stack, working_aligned c]
    rfl
  · rw [call.stack, p.cursor.stack, workingStack, BitVec.toNat_sub_of_le (by
      simpa only [BitVec.le_def, show (496#64).toNat = 496 from rfl] using Nat.le_trans (by decide : 496 ≤ 1824) c.stackAvailable)]
    have enough := c.stackAvailable
    change 48 ≤ c.cpu.sp.toNat - 496
    omega
  · intro hi
    cases hi
    · rw [(add_lanes _).1, geo.a, call.memory]; exact ca.1
    · rw [(add_lanes _).2, geo.a, call.memory]; exact ca.2
  · intro hi
    cases hi
    · rw [(add_lanes _).1, geo.b]; exact cb.1
    · rw [(add_lanes _).2, geo.b]; exact cb.2

#print axioms addInvocation

#print axioms add_lanes
#print axioms add_geometry
#print axioms twist_at

end Crypto.BlsG2Uncompress.ARM64
