import Proofs.BlsG2Uncompress.ARMSquare
import Proofs.BlsFp6Mul.ARMWordValue

set_option maxRecDepth 22000
set_option maxHeartbeats 3200000
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Mul.ARM64 (packed_words)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.BlsFp2MulStandard.ARM64 (left right result stackRegion)
open Crypto.BlsFp2Mul.ARM64 (allocated)

variable {base : Address} {s : State} {x : Element}

structure CubeGeometry (origin e : State) : Prop where
  a : left e = zArea origin
  b : right e = xArea origin
  dst : result e = rhsArea origin
  scratch : stackRegion e = regionSlice (frame origin) 944 384

theorem cube_geometry {origin : State} (p : Squared base origin s x) :
    CubeGeometry origin (entered .cube s) := by
  have call := entered_effect .cube base s p.cursor.pc
  constructor
  · change (⟨(entered .cube s).readReg64 .x0, 96⟩ : Region) = ⟨(zArea origin).base, 96⟩
    rw [call.first, z_base, ← p.cursor.stack]; rfl
  · change (⟨(entered .cube s).readReg64 .x1, 96⟩ : Region) = ⟨(xArea origin).base, 96⟩
    rw [call.second, x_base, ← p.cursor.stack]; rfl
  · change (⟨(entered .cube s).readReg64 .x2, 96⟩ : Region) = ⟨(rhsArea origin).base, 96⟩
    rw [call.third, rhs_base, ← p.cursor.stack]; rfl
  · rw [stackRegion, allocated, call.stack, p.cursor.stack, workingStack, BitVec.sub_sub, frame,
      stackRegion_slice _ _ _ _ (by decide)]
    rfl

def cubeInvocation (c : Invocation base) (p : Squared base c.cpu s x) :
    BlsFp2MulStandard.ARM64.Invocation (mulAt base) := by
  let e := entered .cube s
  have call := entered_effect .cube base s p.cursor.pc
  have geo := cube_geometry p
  have ctx := (LocalState.call (site := .cube) p.toLocalState).2
  have child (a : Address) (m : (stackRegion e).Contains a) : (frame c.cpu).Contains a :=
    local_inside c 944 384 (by decide) (geo.scratch ▸ m)
  have dest (a : Address) (m : (result e).Contains a) : (frame c.cpu).Contains a := by
    rw [geo.dst] at m
    exact local_inside c 1616 96 (by decide) m
  have ca := coeffs_valid p.square (squared_valid x)
  have cb := coeffs_valid p.value p.valid
  refine {
    cpu := e
    pc := call.pc
    running := call.live.trans p.cursor.live
    codeLoaded := ctx.loaded .multiply
    codeValid := c.validCode .multiply
    constantsValid := c.validLiteral .multiplyModulus
    squaredValid := c.validLiteral .modulusSquared
    leftValid := geo.a.symm ▸ local_valid c 1520 96 (by decide)
    rightValid := geo.b.symm ▸ local_valid c 1328 96 (by decide)
    resultValid := geo.dst.symm ▸ local_valid c 1616 96 (by decide)
    stackValid := geo.scratch.symm ▸ local_valid c 944 384 (by decide)
    leftAlias := by
      rw [geo.dst, geo.a]
      exact fun a h => local_disjoint c 1520 96 1616 96 (by decide) (by decide) a ⟨h.2, h.1⟩
    rightAlias := by
      rw [geo.dst, geo.b]
      exact fun a h => local_disjoint c 1328 96 1616 96 (by decide) (by decide) a ⟨h.2, h.1⟩
    stackCode := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inl ⟨.multiply, h.2⟩))
    stackConstant := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inr ⟨.multiplyModulus, h.2⟩))
    stackSquared := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inr ⟨.modulusSquared, h.2⟩))
    stackLeft := by rw [geo.scratch, geo.a]; exact local_disjoint c 944 384 1520 96 (by decide) (by decide)
    stackRight := by rw [geo.scratch, geo.b]; exact local_disjoint c 944 384 1328 96 (by decide) (by decide)
    stackOutput := by rw [geo.scratch, geo.dst]; exact local_disjoint c 944 384 1616 96 (by decide) (by decide)
    outputCode := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inl ⟨.multiply, h.2⟩))
    outputConstants := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inr ⟨.multiplyModulus, h.2⟩))
    outputSquared := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inr ⟨.modulusSquared, h.2⟩))
    stackAlignment := by
      rw [allocated, call.stack, p.cursor.stack, workingStack, BitVec.sub_sub]
      exact local_aligned c 880#64 (by decide)
    resultAlignment := by rw [geo.dst, rhs_base]; exact stack_address_aligned c _ (by decide)
    leftAlignment := by rw [geo.a, z_base]; exact stack_address_aligned c _ (by decide)
    rightAlignment := by rw [geo.b]; exact x_aligned c
    linkAlignment := by rw [call.link]; exact child_return_aligned c .cube
    readLeft := by rw [geo.a]; exact fun a h => ctx.read a (c.readFrame a (local_inside c 1520 96 (by decide) h))
    readRight := by rw [geo.b]; exact fun a h => ctx.read a (c.readFrame a (local_inside c 1328 96 (by decide) h))
    readPool := fun a h => ctx.read a (c.readLiteral .multiplyModulus a h)
    readSquare := fun a h => ctx.read a (c.readLiteral .modulusSquared a h)
    writeOutput := fun a h => ctx.write a (c.writeFrame a (dest a h))
    readStack := fun a h => ctx.read a (c.readFrame a (child a h))
    writeStack := fun a h => ctx.write a (c.writeFrame a (child a h))
    leftLow := by rw [call.memory, geo.a, packed_words]; exact ca.1
    leftHigh := by rw [call.memory, geo.a, packed_words]; exact ca.2
    rightLow := by rw [call.memory, geo.b, packed_words]; exact cb.1
    rightHigh := by rw [call.memory, geo.b, packed_words]; exact cb.2
    modulusValue := ?_
    inverseValue := (ctx.literal_word c .multiplyModulus 48 (by change 56 ≤ 56; decide)).trans
      (c.constants.mulInverse .multiplyModulus (by simp))
    squareValue := ?_ }
  · rw [packed_words]
    exact congrArg BlsFpNeg.Words.value ((ctx.literal_words c .multiplyModulus
      (by change 48 ≤ 56; decide)).trans (c.constants.directModulus .multiplyModulus (by simp))) |>.trans
        BlsFpNeg.modulusWords_value
  · have same := BlsFp2Mul.ARM64.readWords_of_cells _ _ (c.validLiteral .modulusSquared)
      (fun a held => ctx.keepsLiteral a ⟨.modulusSquared, held⟩)
    exact (congrArg Kzg.FrMul.pack same).trans c.constants.squared

#print axioms cubeInvocation

#print axioms cube_geometry

end Crypto.BlsG2Uncompress.ARM64
