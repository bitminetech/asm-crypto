import Proofs.BlsG2Mul.ARMAddResources

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.Baseline (Region)
open EthLib.Cryptography.Bls (G1 G2)

variable {base : Word} {c : Invocation base} {s : State}

structure DoubleReady (c : Invocation base) (s : State) (q : G2) extends Nested c s where
  pc : s.pc = doubleBase base
  left : s.readReg64 .x0 = Slot.acc.addr c.cpu
  target : s.readReg64 .x1 = Slot.result.addr c.cpu
  x : Holds s.mem (Slot.acc.addr c.cpu) q

variable {q : G2}

theorem Nested.smallStack (h : Nested c s) :
    BlsG2Double.ARM64.stackRegion s = slice (stackRegion c.cpu) 1696 896 := by
  change Region.mk (s.sp-896#64) 896 = Region.mk (c.cpu.sp-3264#64+1696#64) 896
  rw [h.sp,work]
  congr 1
  bv_omega

theorem Nested.subset (h : Nested c s) (p : Word) (hit : (BlsG2Double.ARM64.stackRegion s).Contains p) :
    (childStack c.cpu).Contains p := by
  have valid := c.stackValid
  have loc := Crypto.BlsFp12Conjugate.slice_inside _ 1696 896 valid (by change _ ≤ 3264; decide)
    (by decide) p (by rw [← h.smallStack]; exact hit)
  rw [h.smallStack] at hit
  change (c.cpu.sp-3264#64+0#64).toNat ≤ p.toNat ∧ p.toNat < (c.cpu.sp-3264#64+0#64).toNat + 2592
  change (c.cpu.sp-3264#64).toNat ≤ p.toNat ∧ _ at loc
  change _ ∧ p.toNat < (c.cpu.sp-3264#64+1696#64).toNat + 896 at hit
  rw [BitVec.add_zero]
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by
    change (c.cpu.sp-3264#64).toNat+3264 ≤ 2^64 at valid
    change (c.cpu.sp-3264#64).toNat+1696 < 2^64
    omega)] at hit
  exact ⟨loc.1, hit.2⟩

def DoubleReady.resources (h : DoubleReady c s q) : BlsG2Double.ARM64.Resources (doubleBase base) := by
  have src : (BlsG2Double.ARM64.layout s).source = Slot.acc.addr c.cpu := h.left
  have out : (BlsG2Double.ARM64.layout s).destination = Slot.result.addr c.cpu := h.target
  have inside (p : Word) (hit : (BlsG2Double.ARM64.stackRegion s).Contains p) :
      (stackRegion c.cpu).Contains p := c.childStack_inside p (h.subset p hit)
  refine {
    cpu := s, pc := h.pc, live := h.live
    code := by
      intro i
      change (i.program (doubleBase base)).CodeLoaded s.mem
      rw [← double_location]
      exact h.images (.child (.child i))
    codeValid := by rw [← double_location]; exact fun i => c.codeValid (.child (.child i))
    stackValid := by
      rw [h.smallStack]
      exact Crypto.BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change _ ≤ 3264; decide) (by decide)
    sourceValid := by rw [src]; exact c.acc_valid
    outputValid := by rw [out]; exact c.outputValid
    aliases := by rw [src,out]; exact c.apart .result .acc (by decide)
    stackSource := by
      rw [src]
      exact fun p hit => c.childStack_acc p ⟨h.subset p hit.1,hit.2⟩
    stackOutput := by
      rw [out]
      exact fun p hit => c.stackOutput p ⟨inside p hit.1,hit.2⟩
    readSource := fun p hit => h.context.readable _ _ (c.slot_read .acc p (by rw [src] at hit; exact hit))
    readStack := fun p hit => h.context.readable _ _ (c.readStack p (inside p hit))
    writeStack := fun p hit => h.context.writable _ _ (c.writeStack p (inside p hit))
    writeOutput := fun p hit => h.context.writable _ _ (c.writeOutput p (by rw [out] at hit; exact hit))
    aligned := h.alignedSp, alignedReturn := h.aligned, alignedBase := c.aligned_double
    alignedSource := by rw [src]; exact c.aligned_slot .acc
    alignedOutput := by rw [out]; exact c.alignedOutput
    canonical := by
      intro i
      unfold BlsG2Double.inputValue BlsG2Double.inputSlot
      rw [src]
      exact h.x.canonical i
    poolValid := by rw [← double_location]; exact c.poolValid
    squaredValid := by rw [← double_location]; exact c.squaredValid
    squarePoolValid := by rw [← double_location]; exact c.squarePoolValid
    modulusMatches := by rw [← double_location]; exact h.context.modulus
    inverseMatches := by rw [← double_location]; exact h.context.inverse
    squaredMatches := by rw [← double_location]; exact h.context.squared
    squareModuli := by rw [← double_location]; exact h.context.squareModulus
    squareInverse := by rw [← double_location]; exact h.context.squareInv
    stackPool := by
      rw [← double_location]
      exact fun p hit => c.stackPool p ⟨inside p hit.1,hit.2⟩
    outPool := by
      rw [← double_location,out]
      exact fun p hit => c.outPool p hit
    readPool := by
      rw [← double_location]
      exact fun p hit => h.context.readable _ _ (c.readPool p hit)
    stackSquarePool := by
      rw [← double_location]
      exact fun i p hit => c.stackSquarePool i p ⟨inside p hit.1,hit.2⟩
    outSquarePool := by
      rw [← double_location,out]
      exact fun i p hit => c.outSquarePool i p hit
    readSquarePool := by
      rw [← double_location]
      exact fun i p hit => h.context.readable _ _ (c.readSquarePool i p hit)
    stackSquared := by
      rw [← double_location]
      exact fun p hit => c.stackSquared p ⟨inside p hit.1,hit.2⟩
    outSquared := by
      rw [← double_location,out]
      exact fun p hit => c.outSquared p hit
    readSquared := by
      rw [← double_location]
      exact fun p hit => h.context.readable _ _ (c.readSquared p hit)
    stackCode := by
      rw [← double_location]
      exact fun i p hit => c.stackCode (.child (.child i)) p ⟨inside p hit.1,hit.2⟩
    outCode := by
      rw [← double_location,out]
      exact fun i p hit => c.outCode (.child (.child i)) p hit }

#print axioms DoubleReady.resources
end Crypto.BlsG2Mul.ARM64
