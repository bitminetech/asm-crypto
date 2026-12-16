import Proofs.BlsG2Mul.ARMChooseStep
import Proofs.BlsG2MulNegX.ARMGrants

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2MulNegX.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Mul.ARM64 (inputScalar inputPoint)
open EthLib.Cryptography.Bls (blsX)

variable {base : Word} {s : State} {c : Invocation base}

theorem mul_stack (h : FirstCall base c.cpu s) :
    BlsG2Mul.ARM64.stackRegion s = slice (stackRegion c.cpu) 0 3264 := by
  change Region.mk (s.sp-3264#64) 3264 = Region.mk (c.cpu.sp-3360#64+0#64) 3264
  rw [h.stack,BitVec.sub_sub,BitVec.add_zero]
  rfl

theorem mul_inside (h : FirstCall base c.cpu s) (p : Word) (hit : (BlsG2Mul.ARM64.stackRegion s).Contains p) :
    (stackRegion c.cpu).Contains p := by
  rw [mul_stack (c := c) h] at hit
  exact slice_inside _ 0 3264 (c.destValid .stack) (by change _ ≤ 3360; decide) (by decide) p hit

theorem mul_frame (h : FirstCall base c.cpu s) :
    (BlsG2Mul.ARM64.stackRegion s).Disjoint (frame c.cpu) := by
  rw [mul_stack (c := c) h,c.frame_eq]
  exact slices_disjoint _ 0 3264 3264 96 (c.destValid .stack) (by decide) (by change _ ≤ 3360; decide) (by decide) (by decide)

theorem mul_inputs (h : FirstCall base c.cpu s) :
    inputScalar s = blsX ∧ inputPoint s = BlsG2Double.decode (BlsG2Double.readPoint c.cpu.mem (point c.cpu)) ∧
    BlsG2Mul.Canonical s.mem (point c.cpu) := by
  have a := c.initial h
  have holds := c.canonical.holds
  have preserved := holds.preserve (n := s.mem) (c.sourceValid .point) (a.input .point)
  have src : BlsG2Mul.ARM64.point s = point c.cpu := h.src
  have key : BlsG2Mul.ARM64.scalar s = parameter base := h.key
  refine ⟨?_,?_,preserved.canonical⟩
  · unfold inputScalar
    rw [key]
    exact a.scalar
  · unfold inputPoint
    rw [src]
    exact preserved.decode_eq

def mul_resources (c : Invocation base) (h : FirstCall base c.cpu s) :
    BlsG2Mul.ARM64.Resources (mulBase base) := by
  have a := c.initial h
  have ctx := a.context
  have src : BlsG2Mul.ARM64.point s = point c.cpu := h.src
  have key : BlsG2Mul.ARM64.scalar s = parameter base := h.key
  have scalar : BlsG2Mul.ARM64.scalarRegion s = source base c.cpu .scalar := by
    unfold BlsG2Mul.ARM64.scalarRegion
    rw [key]; rfl
  have dst : BlsG2Mul.ARM64.output s = pos c.cpu := h.dst
  have inside := mul_inside (c := c) h
  refine {
    cpu := s
    pc := h.pc
    live := h.live
    code := fun i => a.code (.mul i)
    codeValid := fun i => c.codeValid (.mul i)
    poolValid := c.sourceValid .modulus
    squaredValid := c.sourceValid .squared
    stackValid := by
      rw [mul_stack (c := c) h]
      exact slice_valid _ _ _ (c.destValid .stack) (by change _ ≤ 3360; decide) (by decide)
    sourceValid := by rw [src]; exact c.sourceValid .point
    outputValid := by rw [dst]; exact c.destValid .pos
    disjoint := by rw [src,dst]; exact c.immutable .pos .point
    stackSource := by rw [src]; exact fun p hit => c.immutable .stack .point p ⟨inside p hit.1,hit.2⟩
    stackOutput := by rw [dst]; exact fun p hit => c.disjoint .stack .pos (by decide) p ⟨inside p hit.1,hit.2⟩
    stackPool := fun p hit => c.immutable .stack .modulus p ⟨inside p hit.1,hit.2⟩
    stackSquared := fun p hit => c.immutable .stack .squared p ⟨inside p hit.1,hit.2⟩
    stackCode := fun i p hit => c.separate .stack (.mul i) p ⟨inside p hit.1,hit.2⟩
    outPool := by rw [dst]; exact c.immutable .pos .modulus
    outSquared := by rw [dst]; exact c.immutable .pos .squared
    outCode := by rw [dst]; exact fun i => c.separate .pos (.mul i)
    readSource := by rw [src]; exact fun p hit => a.readable p _ (c.reads .point p hit)
    readPool := fun p hit => a.readable p _ (c.reads .modulus p hit)
    readSquared := fun p hit => a.readable p _ (c.reads .squared p hit)
    readStack := fun p hit => a.readable p _ (c.readDest .stack p (inside p hit))
    writeStack := fun p hit => ctx.writable p _ (c.writes .stack p (inside p hit))
    scalarValid := by rw [scalar]; exact c.sourceValid .scalar
    stackScalar := by rw [scalar]; exact fun p hit => c.immutable .stack .scalar p ⟨inside p hit.1,hit.2⟩
    outScalar := by rw [dst,scalar]; exact c.immutable .pos .scalar
    alignedScalar := by rw [key]; exact c.parameter_aligned
    readScalar := by rw [scalar]; exact fun p hit => a.readable p _ (c.reads .scalar p hit)
    readOutput := by rw [dst]; exact fun p hit => a.readable p _ (c.readDest .pos p hit)
    writeOutput := by rw [dst]; exact fun p hit => ctx.writable p _ (c.writes .pos p hit)
    aligned := by
      change ((s.sp &&& 15#64) == 0#64) = true
      rw [h.stack,c.frame_aligned]; rfl
    alignedReturn := by
      rw [h.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 4 ∣ 8) (Nat.dvd_of_mod_eq_zero c.alignedBase))]
      decide
    alignedSource := by rw [src]; exact c.alignedSource
    alignedOutput := by rw [dst]; exact c.alignedPos
    canonical := by rw [src]; exact (mul_inputs (c := c) h).2.2
    modulusMatches := ctx.modulus
    inverseMatches := ctx.inverse
    squaredMatches := ctx.squared
    alignedBase := c.mul_aligned
    squarePoolValid := fun op => c.sourceValid (.square op)
    stackSquarePool := fun op p hit => c.immutable .stack (.square op) p ⟨inside p hit.1,hit.2⟩
    outSquarePool := by rw [dst]; exact fun op => c.immutable .pos (.square op)
    readSquarePool := fun op p hit => a.readable p _ (c.reads (.square op) p hit)
    squareModuli := ctx.squareModulus
    squareInverse := ctx.squareInv
    oneValid := c.sourceValid .one
    stackOne := fun p hit => c.immutable .stack .one p ⟨inside p hit.1,hit.2⟩
    outOne := by rw [dst]; exact c.immutable .pos .one
    readOne := fun p hit => a.readable p _ (c.reads .one p hit)
    oneMatches := by
      have same := a.constant .one (by change 48 ≤ 48; decide)
      exact (congrArg Crypto.BlsFpNeg.Words.value same).trans c.oneMatches
  }

end Crypto.BlsG2MulNegX.ARM64
