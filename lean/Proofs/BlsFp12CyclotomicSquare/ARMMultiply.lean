import Proofs.BlsFp12CyclotomicSquare.ARMDispatch
import Proofs.BlsFp12MulLine.Values
import Proofs.BlsFp6Mul.ARMWordValue

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.Kzg.FrMul (pack)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFp6Mul (Pair fromFp2 fp2_mul product_reference)
open Crypto.BlsFp12MulLine (decoded_fp2)
open Crypto.BlsFp6Mul.ARM64 (packed_coefficients encoded_representation)
open Crypto.BlsFp12Conjugate (slice_inside)

theorem child_allocated {base : Word} (c : Invocation base) {s : Arm64.State}
    (sp : s.sp = (layout c.cpu).work) : BlsFp2Mul.ARM64.stackRegion s = (layout c.cpu).child := by
  change (⟨s.sp - 384#64, 384⟩ : Region) = ⟨c.cpu.sp - 1248#64 + 0#64, 384⟩
  rw [sp]
  congr 1
  change c.cpu.sp - 864#64 - 384#64 = _
  bv_omega

theorem child_alignment {base : Word} (c : Invocation base) {curr : Arm64.State}
    (atWork : curr.sp = (layout c.cpu).work) :
    Crypto.BlsFp2Mul.ARM64.allocated curr &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change _ &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  change (curr.sp - 384#64).toNat % 16 = 0
  rw [atWork, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  rw [show (384#64).toNat = 384 by decide, Nat.add_mod, c.workAligned]


def multiply_inputs {base : Word} (c : Invocation base) {s : Arm64.State}
    (d : Destination) (a b : Operand)
    (placed : Loaded base s) (ctx : Context base c.cpu s)
    (go : Located base c.cpu s ⟨d, .multiply a b⟩)
    (canA : (readFp2 s.mem (a.address (layout c.cpu))).canonical) (canB : (readFp2 s.mem (b.address (layout c.cpu))).canonical) :
    BlsFp6Mul.ARM64.LeafMul.Invocation (base + BitVec.ofInt 64 arm64MulDelta) := by
  let callee := base + BitVec.ofInt 64 arm64MulDelta
  have pc : s.pc = callee := go.pc
  have dst : s.readReg64 .x0 = d.address (layout c.cpu) := go.output
  have x : s.readReg64 .x1 = a.address (layout c.cpu) := go.first
  have y : s.readReg64 .x2 = b.address (layout c.cpu) := go.second b rfl
  have child := child_allocated c go.stack
  have areaD : BlsFp2Mul.ARM64.result s = fp2Region (d.address (layout c.cpu)) := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [dst]
    rfl
  have areaA : BlsFp2Mul.ARM64.left s = fp2Region (a.address (layout c.cpu)) := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [x]
    rfl
  have areaB : BlsFp2Mul.ARM64.right s = fp2Region (b.address (layout c.cpu)) := by
    change (⟨s.readReg64 .x2, 96⟩ : Region) = _
    rw [y]
    rfl
  have aBounds : BlsFp2Mul.ARM64.values s.mem (a.address (layout c.cpu)) = (readFp2 s.mem (a.address (layout c.cpu))).values :=
    packed_coefficients _ _
  have bBounds : BlsFp2Mul.ARM64.values s.mem (b.address (layout c.cpu)) = (readFp2 s.mem (b.address (layout c.cpu))).values :=
    packed_coefficients _ _
  refine {
    cpu := s
    pc := pc
    running := go.live
    codeLoaded := placed.images .multiply
    codeValid := c.codeValid .multiply
    constantsValid := c.constantsValid
    squaredValid := c.squaredValid
    leftValid := areaA.symm ▸ a.valid (layout_valid c)
    rightValid := areaB.symm ▸ b.valid (layout_valid c)
    resultValid := areaD.symm ▸ d.valid (layout_valid c)
    stackValid := child.symm ▸ child_valid c
    leftAlias := ?_
    rightAlias := ?_
    stackCode := ?_
    stackConstant := ?_
    stackSquared := ?_
    stackLeft := by rw [child, areaA]; exact a.apart_child (layout_valid c)
    stackRight := by rw [child, areaB]; exact b.apart_child (layout_valid c)
    stackOutput := by rw [child, areaD]; exact d.apart_child (layout_valid c)
    outputCode := by rw [areaD]; exact output_code c d .multiply
    outputConstants := by rw [areaD]; exact output_constants c d
    outputSquared := by rw [areaD]; exact output_squared c d
    stackAlignment := child_alignment c go.stack
    resultAlignment := by rw [areaD]; exact output_aligned c d
    leftAlignment := by rw [areaA]; exact pair_aligned c a
    rightAlignment := by rw [areaB]; exact pair_aligned c b
    linkAlignment := go.link
    readLeft := by rw [areaA]; exact read_pair c ctx a
    readRight := by rw [areaB]; exact read_pair c ctx b
    readPool := fun p h => ctx.readable p 1 (c.readConstants p h)
    readSquare := fun p h => ctx.readable p 1 (c.readSquared p h)
    writeOutput := by rw [areaD]; exact operation_write c ctx d
    readStack := by rw [child]; exact fun p h => ctx.readable p 1 (c.readStack p (child_inside c p h))
    writeStack := by rw [child]; exact fun p h => write_ok ctx p 1 (c.writeStack p (child_inside c p h))
    leftLow := ?_
    leftHigh := ?_
    rightLow := ?_
    rightHigh := ?_
    modulusValue := ctx.modulus
    inverseValue := ctx.inverse
    squareValue := ctx.square
  }
  · rw [areaD, areaA]; exact pair_alias c d a
  · rw [areaD, areaB]; exact pair_alias c d b
  · rw [child]; exact fun p both => c.stackCode .multiply p ⟨child_inside c p both.1, both.2⟩
  · rw [child]; exact fun p both => c.stackConstants p ⟨child_inside c p both.1, both.2⟩
  · rw [child]; exact fun p both => c.stackSquared p ⟨child_inside c p both.1, both.2⟩
  · rw [areaA]
    exact (congrArg (fun pair : Pair => pair.1 < BlsFpNeg.modulus) aBounds).mpr canA.1
  · rw [areaA]
    exact (congrArg (fun pair : Pair => pair.2 < BlsFpNeg.modulus) aBounds).mpr canA.2
  · rw [areaB]
    exact (congrArg (fun pair : Pair => pair.1 < BlsFpNeg.modulus) bBounds).mpr canB.1
  · rw [areaB]
    exact (congrArg (fun pair : Pair => pair.2 < BlsFpNeg.modulus) bBounds).mpr canB.2

attribute [local irreducible] runDecoded

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
theorem multiply_execution {base : Word} (c : Invocation base) {s : Arm64.State}
    (d : Destination) (a b : Operand) (placed : Loaded base s) (ctx : Context base c.cpu s)
    (go : Located base c.cpu s ⟨d, .multiply a b⟩)
    (canA : (readFp2 s.mem (a.address (layout c.cpu))).canonical) (canB : (readFp2 s.mem (b.address (layout c.cpu))).canonical) :
    let out := runDecoded BlsFp2Mul.ARM64.code s
    ∃ events, LinkedExecution base s events out ∧
      Step (layout c.cpu) ⟨d, .multiply a b⟩ s.mem out.mem ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ ModeledCPUABI s out ∧
      Replay (Image.program base .multiply) s BlsFp2Mul.ARM64.code events out := by
  let callee := base + BitVec.ofInt 64 arm64MulDelta
  let child := multiply_inputs c d a b placed ctx go canA canB
  have cpu : child.cpu = s := rfl
  obtain ⟨answer, ret, live, abi, frame⟩ := BlsFp6Mul.ARM64.LeafMul.full_serial child
  change BlsFp2Mul.ARM64.values (runDecoded BlsFp2Mul.ARM64.code s).mem (s.readReg64 .x0) =
    BlsFp2Mul.reference (BlsFp2Mul.ARM64.encoded s.mem (s.readReg64 .x1))
      (BlsFp2Mul.ARM64.encoded s.mem (s.readReg64 .x2)) at answer
  rw [packed_coefficients, ← product_reference, encoded_representation, encoded_representation,
    go.output, go.first, go.second b rfl] at answer
  obtain ⟨events, replay⟩ :=
    BlsFp2Mul.ARM64.path_of_running (show s.pc = callee from go.pc) (placed.images .multiply) live
  have trace : Replay (Image.program base .multiply) s BlsFp2Mul.ARM64.code events
      (runDecoded BlsFp2Mul.ARM64.code s) := replay
  refine ⟨events, Crypto.ARM64.Linked.replay_linked (imageAt := Image.program base) (routine := .multiply) trace BlsFp2Mul.ARM64.allowedCode, ⟨?_, ?_⟩, ret, live, abi, trace⟩
  · refine ⟨decode2 (readFp2 s.mem (a.address (layout c.cpu))) * decode2 (readFp2 s.mem (b.address (layout c.cpu))), ?_, ?_⟩
    · cases a <;> cases b <;> rfl
    · rw [fp2_mul]
      simp only [decode2, decoded_fp2 _ canA, decoded_fp2 _ canB]
      exact answer
  · intro p spill written
    apply frame p
    · change ¬(⟨s.readReg64 .x0, 96⟩ : Region).Contains p
      rw [go.output]
      exact written
    · change ¬(BlsFp2Mul.ARM64.stackRegion s).Contains p
      rwa [child_allocated c go.stack]

end Crypto.BlsFp12CyclotomicSquare.ARM64
