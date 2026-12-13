import Proofs.BlsPsi.ARMInvocation
import Proofs.BlsG2Affine.ARMPaired

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsPsi2 (stateArea xyArea)
set_option maxRecDepth 14000
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)

namespace Affine
export Crypto.BlsG2Affine.ARM64 (Invocation SamePublic SerialResult inputArea outputArea inputPoint)
end Affine

structure AffineEntry {base : Address} (c : Invocation base) (s : State) : Prop where
  pc : s.pc = affineAt base
  live : s.status = .Running
  stack : s.sp = c.cpu.sp-384#64
  alignedCode : (affineAt base).toNat % 4 = 0
  alignedStack : s.spAligned = true
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  input : s.readReg64 .x0 = (pointArea c.cpu).base
  output : s.readReg64 .x1 = (scratch c.cpu).base
  outputAligned : (s.readReg64 .x1).toNat % 8 = 0
  available : Crypto.BlsG2Affine.ARM64.stackBytes ≤ s.sp.toNat
  read : ∀ p, c.cpu.mem.canRead p 1 = true → s.mem.canRead p 1 = true
  write : ∀ p, c.cpu.mem.canWrite p 1 = true → s.mem.canWrite p 1 = true
  loaded : ∀ i, (imageAt base i).CodeLoaded s.mem
  point : Affine.inputPoint s = Crypto.BlsPsi2.readPoint c.cpu.mem (pointArea c.cpu).base
  exponent : (readWords s.mem (BlsFpInverse.ARM64.Standard.exponentArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base).value =
      EthLib.Cryptography.Bls.Fp.modulus - 2
  one : (readWords s.mem (BlsFpInverse.ARM64.Standard.oneArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base).value =
      Crypto.BlsFpPow.montgomeryOne
  modulus : readWords s.mem (BlsFpInverse.ARM64.Standard.modulusArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base = modulusWords
  inverse : s.mem.read64 ((BlsFpInverse.ARM64.Standard.modulusArea
    (BlsFp2Inverse.ARM64.inverseAt (BlsG2Affine.ARM64.inverseBase (affineAt base)))).base+48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  square : Crypto.Kzg.FrMul.pack
    (BlsFp2Mul.ARM64.readWords s.mem (BlsG2Affine.ARM64.mulConstants (affineAt base)).base 12) =
      BlsFpNeg.modulus * BlsFpNeg.modulus

  affineMulPoolValue : readWords s.mem (Crypto.BlsG2Affine.ARM64.mulPool (affineAt base)).base =
    Crypto.BlsFpNeg.modulusWords
  affineMulPoolInverse : s.mem.read64 ((Crypto.BlsG2Affine.ARM64.mulPool
    (affineAt base)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  affineInverseAddValue : readWords s.mem (Crypto.BlsFp2Inverse.ARM64.addConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).base = Crypto.BlsFpNeg.modulusWords
  affineInverseNegateValue : readWords s.mem (Crypto.BlsFp2Inverse.ARM64.negateConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (affineAt base))).base = Crypto.BlsFpNeg.modulusWords
  affineSquarePoolValue : ∀ op, readWords s.mem (Crypto.BlsFp2SquareStandard.ARM64.constants
    (Crypto.BlsG2Affine.ARM64.squareBase (affineAt base)) op).base = Crypto.BlsFpNeg.modulusWords

private theorem affine_frame_inside {base : Address} (c : Invocation base) {p : Address} :
    (affineFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 0+1552 ≤ 1936; decide) p

private theorem affine_scratch_disjoint {base : Address} (c : Invocation base) :
    (affineFrame c.cpu).Disjoint (scratch c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by change 0+1552 ≤ 1552; decide) (by change 1552+288 ≤ 1936; decide)

def affineOutput (s : State) : Region := Crypto.HMACSHA256.regionSlice (scratch s) 0 192

theorem affine_output_shape (s : State) : affineOutput s = xyArea (s.sp-384#64) := by
  rw [affineOutput, scratch_shape]
  simp [Crypto.HMACSHA256.regionSlice, stateArea, xyArea]

theorem affine_output_valid {base : Address} (c : Invocation base) : (affineOutput c.cpu).Valid :=
  Crypto.HMACSHA256.regionSlice_valid _ _ _ (scratch_valid c) (by change 0+192 ≤ 288; decide)

theorem affine_output_inside {base : Address} (c : Invocation base) {p : Address} :
    (affineOutput c.cpu).Contains p → (scratch c.cpu).Contains p :=
  regionSlice_inside _ _ _ (scratch_valid c) (by change 0+192 ≤ 288; decide) p

def affineInvocation {base : Address} {c : Invocation base} {s : State}
    (ready : AffineEntry c s) : Affine.Invocation (affineAt base) := by
  have input : Affine.inputArea s = pointArea c.cpu := by
    change stateArea (s.readReg64 .x0) = pointArea c.cpu
    rw [ready.input]
    rfl
  have output : Affine.outputArea s = affineOutput c.cpu := by
    change xyArea (s.readReg64 .x1) = affineOutput c.cpu
    rw [ready.output]
    rw [scratch_shape, affine_output_shape]
    rfl
  have child : Crypto.BlsG2Affine.ARM64.frame s = affineFrame c.cpu := by
    unfold Crypto.BlsG2Affine.ARM64.frame
    rw [ready.stack, ← affine_frame_shape]
  have exclusive (p : Address) (h : (Crypto.BlsG2Affine.ARM64.scope (affineAt base) s).exclusive p) :
      (scope base c.cpu).exclusive p := by
    change (Affine.outputArea s).Contains p ∨ (Crypto.BlsG2Affine.ARM64.frame s).Contains p at h
    rw [output,child] at h
    exact .inr (h.elim (fun h => scratch_inside c (affine_output_inside c h)) (affine_frame_inside c))
  refine {
    cpu := s, pc := ready.pc, live := ready.live, alignedPC := ready.alignedCode,
    alignedSP := ready.alignedStack, alignedReturn := ready.linkAligned,
    alignedInput := ?_, alignedOutput := ready.outputAligned, stackAvailable := ready.available,
    validInput := input.symm ▸ c.pointValid, validOutput := output.symm ▸ affine_output_valid c,
    inputOutput := ?_, inputStack := ?_, outputStack := ?_,
    validCode := fun i => c.validCode (.affine i), loaded := fun i => ready.loaded (.affine i),
    mulPoolValid := c.affineMulPoolValid,
    inverseAddValid := c.affineInverseAddValid,
    inverseNegateValid := c.affineInverseNegateValid,
    squarePoolValid := c.affineSquarePoolValid,
    mulPoolValue := ready.affineMulPoolValue,
    mulPoolInverse := ready.affineMulPoolInverse,
    inverseAddValue := ready.affineInverseAddValue,
    inverseNegateValue := ready.affineInverseNegateValue,
    squarePoolValue := ready.affineSquarePoolValue,
    validSquare := c.affineSquareValid, exponentValid := c.affineExponentValid,
    exponentAligned := c.affineExponentAligned, oneValid := c.affineOneValid,
    modulusValid := c.affineModulusValid, noCodeWrite := ?_, noConstantWrite := ?_,
    readInput := ?_, writeOutput := ?_, readStack := ?_, writeStack := ?_, readConstants := ?_,
    canonical := ?_, exponentValue := ready.exponent, oneValue := ready.one,
    modulusValue := ready.modulus, inverseValue := ready.inverse, squareValue := ready.square
  }
  · change (s.readReg64 .x0).toNat % 8 = 0
    rw [ready.input]
    exact c.alignedPoint
  · rw [input,output]
    exact fun p h => c.stackPoint p ⟨scratch_inside c (affine_output_inside c h.2),h.1⟩
  · rw [input,child]
    exact fun p h => c.stackPoint p ⟨affine_frame_inside c h.2,h.1⟩
  · rw [output,child]
    exact fun p h => affine_scratch_disjoint c p ⟨h.2, affine_output_inside c h.1⟩
  · rintro p owned ⟨tag,inCode⟩
    exact c.noCodeWrite p (exclusive p owned) ⟨.affine tag,inCode⟩
  · exact fun p owned const => c.noConstantWrite p (exclusive p owned) (.inr (.inr (.inl const)))
  · intro p inside
    rw [input] at inside
    exact ready.read p (c.readPoint p inside)
  · intro p inside
    rw [output] at inside
    exact ready.write p (c.writeStack p (scratch_inside c (affine_output_inside c inside)))
  · intro p inside
    rw [child] at inside
    exact ready.read p (c.readStack p (affine_frame_inside c inside))
  · intro p inside
    rw [child] at inside
    exact ready.write p (c.writeStack p (affine_frame_inside c inside))
  · intro p inside
    exact ready.read p (c.readConstants p (.inr (.inr (.inl inside))))
  · rw [ready.point]
    exact c.canonical

theorem affine_paired {base : Address} {c d : Invocation base} {s t : State}
    (readyL : AffineEntry c s) (readyR : AffineEntry d t) (same : Affine.SamePublic s t) :
    ∃ left right events, events.length ≤ Crypto.BlsG2Affine.ARM64.instructionBound ∧
      LinkedExecution (imageAt base) s events left ∧ LinkedExecution (imageAt base) t events right ∧
      Affine.SerialResult (affineInvocation readyL) left ∧ Affine.SerialResult (affineInvocation readyR) right := by
  obtain ⟨left,right,events,bound,runL,runR,resultL,resultR⟩ :=
    Crypto.BlsG2Affine.ARM64.paired (affineInvocation readyL) (affineInvocation readyR) same
  exact ⟨left,right,events,bound,embed_affine runL,embed_affine runR,resultL,resultR⟩

end Crypto.BlsPsi.ARM64
