import Proofs.BlsMiller.ARMCall
import Proofs.BlsFp6Mul.ARMRegisterFrame
import Proofs.BlsFp2MulStandard.ARMTrace
import Proofs.BlsFp6Mul.ARMLeafMul
import Proofs.BlsFp2MulStandard.ARMFinish
import Proofs.BlsPsi.ARMMulChild

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

namespace Crypto.BlsMiller.ARM64.multiply

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Mul.ARM64 (packed_words packed_coefficients encoded_representation)
namespace Mul
export Crypto.BlsFp2MulStandard.ARM64 (Invocation result left right stackRegion code full_serial path_of_running allowedCode)
export Crypto.BlsFp2Mul.ARM64 (values)
end Mul
open Crypto.Kzg.FrMul (pack)
open Crypto.Poly1305.ARM64 (Replay)


open Crypto.BlsG2Double (Pair)
open Arm64 (State)

variable {k : Bool} {base : Word} {s t : State} {l : Layout} {own : Nat} {lhs rhs dest : Slot}

def invocation (c : Call k base l own s ⟨.mul,lhs,rhs,dest⟩) :
    Mul.Invocation (anchor k base .mul) := by
  have b := c.ctx.bounds
  have v := b.space.valid
  have d : s.readReg64 .x2 = (l.slot dest).base := c.output
  have x : s.readReg64 .x0 = (l.slot lhs).base := c.first
  have y : s.readReg64 .x1 = (l.slot rhs).base := c.secondArg
  have child : Mul.stackRegion s = below l 384 0 := c.frame 384
  have room : 384 + 0 ≤ l.spill.bytes := b.room
  have areaD : Mul.result s = l.slot dest := by
    change (⟨s.readReg64 .x2, 96⟩ : Region) = _
    rw [d]
    rfl
  have areaA : Mul.left s = l.slot lhs := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [x]
    rfl
  have areaB : Mul.right s = l.slot rhs := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [y]
    rfl
  have aBounds : BlsFp2Mul.ARM64.values s.mem (l.slot lhs).base = slotValue l s.mem lhs :=
    packed_coefficients _ _
  have bBounds : BlsFp2Mul.ARM64.values s.mem (l.slot rhs).base = slotValue l s.mem rhs :=
    packed_coefficients _ _
  refine {
    cpu := s
    pc := c.pc
    running := c.live
    codeLoaded := c.ctx.code .multiply
    codeValid := b.codeValid .multiply
    constantsValid := b.poolValid
    squaredValid := b.squaredValid
    leftValid := by rw [areaA]; exact Layout.slot_valid v c.ports.left
    rightValid := by rw [areaB]; exact Layout.slot_valid v c.ports.right
    resultValid := by rw [areaD]; exact Layout.slot_valid v c.ports.output
    stackValid := by rw [child]; exact b.space.below_valid room (by decide)
    leftAlias := by rw [areaD,areaA]; exact c.ports.leftSep
    rightAlias := by rw [areaD,areaB]; exact c.ports.rightSep
    stackCode := by rw [child]; exact b.space.below_fixed room (by decide) (b.codeFixed .multiply)
    stackConstant := by rw [child]; exact b.space.below_fixed room (by decide) b.poolFixed
    stackSquared := by rw [child]; exact b.space.below_fixed room (by decide) b.squaredFixed
    stackLeft := by rw [child,areaA]; exact b.space.below_slot room (by decide) c.ports.left
    stackRight := by rw [child,areaB]; exact b.space.below_slot room (by decide) c.ports.right
    stackOutput := by rw [child,areaD]; exact b.space.below_slot room (by decide) c.ports.output
    outputCode := by rw [areaD]; exact c.fixed (b.codeFixed .multiply)
    outputConstants := by rw [areaD]; exact c.fixed b.poolFixed
    outputSquared := by rw [areaD]; exact c.fixed b.squaredFixed
    stackAlignment := BlsG2Double.ARM64.aligned_sub _ 384#64 (beq_iff_eq.mp c.sp) (by decide)
    resultAlignment := by rw [areaD]; exact b.aligned.slot dest
    leftAlignment := by rw [areaA]; exact b.aligned.slot lhs
    rightAlignment := by rw [areaB]; exact b.aligned.slot rhs
    linkAlignment := c.link
    readLeft := by rw [areaA]; exact c.ctx.memory.read_slot c.ports.left c.leftRead
    readRight := by rw [areaB]; exact c.ctx.memory.read_slot c.ports.right c.rightRead
    readPool := c.ctx.readPool
    readSquare := c.ctx.readSquared
    writeOutput := by rw [areaD]; exact c.ctx.memory.write_slot c.ports.output c.ports.writable
    readStack := by rw [child]; exact (c.ctx.memory.below room (by decide)).1
    writeStack := by rw [child]; exact (c.ctx.memory.below room (by decide)).2
    leftLow := ?_
    leftHigh := ?_
    rightLow := ?_
    rightHigh := ?_
    modulusValue := by
      change pack (BlsFp2Mul.ARM64.readWords s.mem (constantPool k base).base 6) = _
      rw [packed_words,c.ctx.modulus,BlsFpNeg.modulusWords_value]
    inverseValue := c.ctx.inverse
    squareValue := c.ctx.squared
  }
  · rw [areaA]
    exact (congrArg (fun pair : Pair => pair.1 < BlsFpNeg.modulus) aBounds).mpr c.operands.left.1
  · rw [areaA]
    exact (congrArg (fun pair : Pair => pair.2 < BlsFpNeg.modulus) aBounds).mpr c.operands.left.2
  · rw [areaB]
    exact (congrArg (fun pair : Pair => pair.1 < BlsFpNeg.modulus) bBounds).mpr c.operands.right.1
  · rw [areaB]
    exact (congrArg (fun pair : Pair => pair.2 < BlsFpNeg.modulus) bBounds).mpr c.operands.right.2

attribute [local irreducible] runDecoded


theorem execution (c : Call k base l own s ⟨.mul,lhs,rhs,dest⟩) :
    let out := runDecoded Mul.code s
    ∃ es, Returns k base l s ⟨.mul,lhs,rhs,dest⟩ es out ∧
      Replay (BlsFp2MulStandard.ARM64.image (anchor k base .mul)) s Mul.code es out := by
  let child := invocation c
  have cpu : child.cpu = s := rfl
  have effect := Crypto.BlsPsi.ARM64.mul_effect_at child
  rw [cpu] at effect
  have d : s.readReg64 .x2 = (l.slot dest).base := c.output
  have x : s.readReg64 .x0 = (l.slot lhs).base := c.first
  have y : s.readReg64 .x1 = (l.slot rhs).base := c.secondArg
  obtain ⟨events,replay⟩ := Mul.path_of_running (base := anchor k base .mul) c.pc
    (c.ctx.code .multiply) effect.live
  refine ⟨events,⟨replay_multiply replay Mul.allowedCode,
    ⟨c.ports.output,c.ports.writable,?_,?_⟩,effect.ret,effect.live,effect.abi.stack,
    BlsFp6Mul.ARM64.ModeledCPUABI.register_frame effect.abi⟩,replay⟩
  · have answer := effect.value
    change (readFp2 (runDecoded Mul.code s).mem (s.readReg64 .x2)).values =
      BlsFp6Mul.product (readFp2 s.mem (s.readReg64 .x0)).values (readFp2 s.mem (s.readReg64 .x1)).values at answer
    rw [d,x,y] at answer
    exact answer
  · intro p spill written
    apply effect.outside p
    · change ¬(⟨s.readReg64 .x2, 96⟩ : Region).Contains p
      simpa only [d] using written
    · have region : Mul.stackRegion s = below l 384 0 := c.frame 384
      rw [region]
      exact fun hit => spill (c.ctx.bounds.space.below_spill c.ctx.bounds.room (by decide) p hit)

#print axioms invocation

#print axioms execution

end Crypto.BlsMiller.ARM64.multiply
