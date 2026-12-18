import Proofs.BlsSimpleSwu.ARMWrite
import Proofs.BlsFp2MulStandard.ARMEqual
import Proofs.BlsFp6Mul.ARMWordValue

set_option maxRecDepth 22000
set_option maxHeartbeats 3200000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.ARM64 (packed_words)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.BlsFp2MulStandard.ARM64 (left right result stackRegion)
open Crypto.BlsFp2Mul.ARM64 (allocated)

inductive Times where
  | scale | timesA | exceptionX | ratio | normalX | secondX

def Times.site : Times → CallSite
  | .scale => .scale
  | .timesA => .timesA
  | .exceptionX => .exceptionX
  | .ratio => .ratio
  | .normalX => .normalX
  | .secondX => .secondX

def Times.lhs : Times → Operand
  | .scale => .coeff 2
  | .timesA => .coeff 2
  | .exceptionX => .coeff 1
  | .ratio => .work 4
  | .normalX => .work 8
  | .secondX => .work 1

def Times.rhs : Times → Operand
  | .scale => .work 0
  | .timesA => .coeff 0
  | .exceptionX => .work 8
  | .ratio => .work 7
  | .normalX => .work 7
  | .secondX => .work 3

def Times.target : Times → Fin 9
  | .scale => 1
  | .timesA => 7
  | .exceptionX => 3
  | .ratio => 8
  | .normalX => 3
  | .secondX => 5

theorem Times.separate (op : Times) :
    Operand.work op.target ≠ op.lhs ∧ Operand.work op.target ≠ op.rhs := by
  cases op <;> decide

variable {base : Address} {s : State} {op : Times}

structure MulReady (base : Address) (origin current : State) (op : Times) : Prop extends
    LocalState base origin current op.site.start where
  lhs : reduced (read (layout base origin) current.mem op.lhs)
  rhs : reduced (read (layout base origin) current.mem op.rhs)

structure MulGeometry (base : Address) (origin e : State) (op : Times) : Prop where
  a : left e = op.lhs.region (layout base origin)
  b : right e = op.rhs.region (layout base origin)
  dst : result e = (Operand.work op.target).region (layout base origin)
  scratch : stackRegion e = childArea origin 384

theorem mul_geometry {origin : State} (p : MulReady base origin s op) :
    MulGeometry base origin (entered op.site s) op := by
  have call := entered_effect op.site base s p.cursor.pc
  constructor
  · change (⟨(entered op.site s).readReg64 .x0, 96⟩ : Region) = _
    rw [call.first]
    cases op <;> simp [Times.site, Times.lhs, CallSite.first, p.cursor.stack, p.cursor.table, Operand.region,
      layout, Layout.tableArea, Layout.workArea, regionSlice]
  · change (⟨(entered op.site s).readReg64 .x1, 96⟩ : Region) = _
    rw [call.second]
    cases op <;> simp [Times.site, Times.rhs, CallSite.second, p.cursor.stack, p.cursor.table, Operand.region,
      layout, Layout.tableArea, Layout.workArea, regionSlice]
  · change (⟨(entered op.site s).readReg64 .x2, 96⟩ : Region) = _
    rw [call.third]
    cases op <;> simp [Times.site, Times.target, CallSite.third, p.cursor.stack, Operand.region,
      layout, Layout.workArea, regionSlice]
  · rw [stackRegion, allocated, call.stack, p.cursor.stack, workingStack, BitVec.sub_sub,
      childArea, frame, stackRegion_slice _ _ _ _ (by decide)]
    rfl

def mulInvocation (c : Invocation base) (p : MulReady base c.cpu s op) :
    BlsFp2MulStandard.ARM64.Invocation (mulAt base) := by
  let e := entered op.site s
  have v := layout_valid c
  have call := entered_effect op.site base s p.cursor.pc
  have geo := mul_geometry p
  have ctx := (LocalState.call (site := op.site) p.toLocalState).2
  have child (a : Address) (m : (stackRegion e).Contains a) : (frame c.cpu).Contains a :=
    local_inside c 1072 384 (by decide) (show (childArea c.cpu 384).Contains a from geo.scratch ▸ m)
  have dest (a : Address) (m : (result e).Contains a) : (frame c.cpu).Contains a := by
    rw [geo.dst] at m
    exact slot_inside c op.target m
  refine {
    cpu := e
    pc := by rw [call.pc]; cases op <;> rfl
    running := call.live.trans p.cursor.live
    codeLoaded := ctx.loaded .multiply
    codeValid := c.validCode .multiply
    constantsValid := c.validLiteral .multiplyModulus
    squaredValid := c.validLiteral .modulusSquared
    leftValid := geo.a.symm ▸ Operand.valid v op.lhs
    rightValid := geo.b.symm ▸ Operand.valid v op.rhs
    resultValid := geo.dst.symm ▸ Operand.valid v (.work op.target)
    stackValid := geo.scratch.symm ▸ local_valid c 1072 384 (by decide)
    leftAlias := by rw [geo.dst, geo.a]; exact Operand.distinct v op.separate.1
    rightAlias := by rw [geo.dst, geo.b]; exact Operand.distinct v op.separate.2
    stackCode := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inl ⟨.multiply, h.2⟩))
    stackConstant := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inr ⟨.multiplyModulus, h.2⟩))
    stackSquared := fun a h => c.separated a (.inr (child a h.1)) (.inr (.inr ⟨.modulusSquared, h.2⟩))
    stackLeft := by
      rw [geo.scratch, geo.a]
      exact fun a h => Operand.apart v op.lhs a ⟨child_inside c 384 (by decide) h.1,h.2⟩
    stackRight := by
      rw [geo.scratch, geo.b]
      exact fun a h => Operand.apart v op.rhs a ⟨child_inside c 384 (by decide) h.1,h.2⟩
    stackOutput := by
      rw [geo.scratch, geo.dst]
      exact fun a h => Operand.apart v (.work op.target) a ⟨child_inside c 384 (by decide) h.1,h.2⟩
    outputCode := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inl ⟨.multiply, h.2⟩))
    outputConstants := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inr ⟨.multiplyModulus, h.2⟩))
    outputSquared := fun a h => c.separated a (.inr (dest a h.1)) (.inr (.inr ⟨.modulusSquared, h.2⟩))
    stackAlignment := by
      rw [allocated, call.stack, p.cursor.stack, workingStack, BitVec.sub_sub]
      exact local_aligned c 1360#64 (by decide)
    resultAlignment := by rw [geo.dst]; exact operand_aligned c (.work op.target)
    leftAlignment := by rw [geo.a]; exact operand_aligned c op.lhs
    rightAlignment := by rw [geo.b]; exact operand_aligned c op.rhs
    linkAlignment := by rw [call.link]; exact child_return_aligned c op.site
    readLeft := by rw [geo.a]; exact operand_read c ctx op.lhs
    readRight := by rw [geo.b]; exact operand_read c ctx op.rhs
    readPool := fun a h => ctx.read a (c.readLiteral .multiplyModulus a h)
    readSquare := fun a h => ctx.read a (c.readLiteral .modulusSquared a h)
    writeOutput := fun a h => ctx.write a (c.writeFrame a (dest a h))
    readStack := fun a h => ctx.read a (c.readFrame a (child a h))
    writeStack := fun a h => ctx.write a (c.writeFrame a (child a h))
    leftLow := by rw [call.memory, geo.a, packed_words]; exact p.lhs.1
    leftHigh := by rw [call.memory, geo.a, packed_words]; exact p.lhs.2
    rightLow := by rw [call.memory, geo.b, packed_words]; exact p.rhs.1
    rightHigh := by rw [call.memory, geo.b, packed_words]; exact p.rhs.2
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

#print axioms mulInvocation

#print axioms Times.separate
#print axioms mul_geometry

end Crypto.BlsSimpleSwu.ARM64
