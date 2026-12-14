import Proofs.BlsFp12CyclotomicPow.X86ChildRun
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Mul (values element fromFp12 toFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (values_canonical values_recover)
open EthLib.Cryptography.Bls (Fp12)


open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsFp6Mul.X86_64 (restriction_subset)

def anchorPC (s : Cpu) (k : Child) := k.image.address s

theorem anchor_public {s t : Cpu} (same : SamePublic s t) (k : Child) : anchorPC s k = anchorPC t k := by
  cases k
  · exact congrArg (· + BitVec.ofInt 64 x86SquareDelta) same.pc
  · exact congrArg (· + BitVec.ofInt 64 x86MultiplyDelta) same.pc

def Child.limit : Child → Nat
  | .square => BlsFp12CyclotomicSquareStandard.X86_64.instructionBound
  | .multiply => BlsFp12MulStandard.X86_64.instructionBound

section
open Crypto.BlsFp12CyclotomicSquareStandard.X86_64 (inputValue outputValue)

noncomputable def squareCall {base : Val} (c : Invocation base) {child : Cpu} {i : Fin 64} {a : Fp12}
    (h : Prepared c.cpu child .square i a) : BlsFp12CyclotomicSquareStandard.X86_64.Invocation (anchorPC c.cpu .square) :=
  square_invocation c child h.loc h.facts h.ctx h.operand h.arg (values_canonical _ _ a h.value)

theorem squarePost {base : Val} (c : Invocation base) {s child out : Cpu} {i : Fin 64} {a : Fp12}
    (h : Prepared c.cpu child .square i a) {events : List Event}
    (run : BlsFp12CyclotomicSquareStandard.X86_64.Path child (squareCall c h).authority child events out)
    (result : BlsFp12CyclotomicSquareStandard.X86_64.SerialResult (squareCall c h) out) :
    Path c.cpu c.authority child events out ∧ CallResult c.cpu s out .square i (a.cyclotomicSquare) := by
  have acc := h.value
  have value := result.value
  have input : BlsFp12CyclotomicSquareStandard.decode (inputValue child) = a := by
    change values (byteView child.mem) (resultRegion c.cpu).base = _ at acc
    have reg : child.regs.get .rdi = (resultRegion c.cpu).base := h.operand
    rw [← reg] at acc
    exact values_recover _ _ a acc
  change outputValue child out = BlsFp12CyclotomicSquareStandard.reference (inputValue child) at value
  rw [BlsFp12CyclotomicSquareStandard.reference,input] at value
  have dst : child.regs.get .rsi = (scratch c.cpu).base := h.arg
  change values (byteView out.mem) (child.regs.get .rsi) = _ at value
  rw [dst] at value
  have output : BlsFp12CyclotomicSquareStandard.X86_64.outputArea child = scratch c.cpu := by
    change (⟨child.regs.get .rsi,576⟩ : Region) = _
    rw [dst]
    rfl
  have frame := result.frame
  change ∀ p, ¬(BlsFp12CyclotomicSquareStandard.X86_64.frame child).Contains p → ¬(BlsFp12CyclotomicSquareStandard.X86_64.outputArea child).Contains p → out.mem.read p = child.mem.read p at frame
  rw [output] at frame
  refine ⟨?_,return_child c h result.returns result.stack result.saved result.live ?_ ?_ value⟩
  · have loc : child.rip = (squareAnchor c.cpu).rip := h.loc
    simpa only [List.append_nil] using Path.square loc (restriction_subset c.authority
      (BlsFp12CyclotomicSquareStandard.X86_64.scope child)) run (.nil out)
  · intro p awayStack awayResult
    apply frame p
    · exact fun hit => awayStack (sqStackInside c h.facts p hit)
    · exact fun hit => awayStack (scratch_inside c p hit)
  · intro p saved
    apply frame p
    · rw [square_stack_slice h.facts.sp]
      exact fun h => slices_disjoint _ 1216 1704 3512 48 c.stackValid (by decide)
        (by change 3512 + 48 ≤ 3560; decide) (by decide) (by decide) p ⟨h,saved⟩
    · exact fun h => slices_disjoint _ 2928 576 3512 48 c.stackValid (by decide)
        (by change 3512 + 48 ≤ 3560; decide) (by decide) (by decide) p ⟨h,saved⟩
end

section
open Crypto.BlsFp12MulStandard.X86_64 (inputValue outputValue otherValue)

noncomputable def multiplyCall {base : Val} (c : Invocation base) {child : Cpu} {i : Fin 64} {a : Fp12}
    (h : Prepared c.cpu child .multiply i a) : BlsFp12MulStandard.X86_64.Invocation (anchorPC c.cpu .multiply) :=
  multiply_invocation c child h.loc h.facts h.ctx h.operand h.arg (h.dst rfl) (values_canonical _ _ a h.value)

theorem multiplyPost {base : Val} (c : Invocation base) {s child out : Cpu} {i : Fin 64} {a : Fp12}
    (h : Prepared c.cpu child .multiply i a) {events : List Event}
    (run : BlsFp12MulStandard.X86_64.Path child (multiplyCall c h).authority child events out)
    (result : BlsFp12MulStandard.X86_64.SerialResult (multiplyCall c h) out) :
    Path c.cpu c.authority child events out ∧ CallResult c.cpu s out .multiply i (a * baseValue c.cpu) := by
  have acc := h.value
  have value := result.value
  have input : toFp12 (inputValue child) = a := by
    change values (byteView child.mem) (scratch c.cpu).base = _ at acc
    have reg : child.regs.get .rdi = (scratch c.cpu).base := h.operand
    rw [← reg] at acc
    exact values_recover _ _ a acc
  have other : otherValue child = element (byteView c.cpu.mem) (baseRegion c.cpu).base := by
    change element (byteView child.mem) (child.regs.get .rsi) = _
    have reg : child.regs.get .rsi = (baseRegion c.cpu).base := h.arg
    rw [reg,h.ctx.baseValue c]
  change outputValue child out = fromFp12 (toFp12 (inputValue child) * toFp12 (otherValue child)) at value
  rw [input,other] at value
  have dst : child.regs.get .rdx = (resultRegion c.cpu).base := h.dst rfl
  change values (byteView out.mem) (child.regs.get .rdx) = _ at value
  rw [dst] at value
  have output : BlsFp12MulStandard.X86_64.outputArea child = resultRegion c.cpu := by
    change (⟨child.regs.get .rdx,576⟩ : Region) = _
    rw [dst]
    rfl
  have frame := result.frame
  change ∀ p, ¬(BlsFp12MulStandard.X86_64.frame child).Contains p → ¬(BlsFp12MulStandard.X86_64.outputArea child).Contains p → out.mem.read p = child.mem.read p at frame
  rw [output] at frame
  refine ⟨?_,return_child c h result.returns result.stack result.saved result.live ?_ ?_ value⟩
  · have loc : child.rip = (multiplyAnchor c.cpu).rip := h.loc
    simpa only [List.append_nil] using Path.multiply loc (restriction_subset c.authority
      (BlsFp12MulStandard.X86_64.scope child)) run (.nil out)
  · intro p awayStack awayResult
    apply frame p
    · exact fun hit => awayStack (mulStackInside c h.facts p hit)
    · exact awayResult
  · intro p saved
    apply frame p
    · rw [multiply_stack_slice h.facts.sp]
      exact fun h => slices_disjoint _ 0 2920 3512 48 c.stackValid (by decide)
        (by change 3512 + 48 ≤ 3560; decide) (by decide) (by decide) p ⟨h,saved⟩
    · exact fun h => c.stackResult p ⟨savedArea_inside c p saved,h⟩
end

end Crypto.BlsFp12CyclotomicPow.X86_64
