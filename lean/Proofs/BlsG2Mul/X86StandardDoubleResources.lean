import Proofs.BlsG2Mul.X86StandardNested
import Proofs.BlsG2Mul.X86StandardChildren

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5800000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open EthLib.Cryptography.Bls (G1 G2)
variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c : Invocation base} {s : Cpu} {q r : G2} {src dst : Slot}

structure DoubleReady (c : Invocation base) (s : Cpu) (q : G2) extends Nested c s where
  pc : s.rip = doubleBase base
  left : s.regs.get .rdi = Slot.acc.addr c.cpu
  target : s.regs.get .rsi = Slot.result.addr c.cpu
  x : Holds (byteView s.mem) (Slot.acc.addr c.cpu) q

theorem Nested.doubleStack (h : Nested c s) :
    BlsG2Double.X86_64.stackRegion s = slice (childStack c.cpu) 1600 856 := by
  change Region.mk (s.regs.get .rsp - 856#64) 856 =
    Region.mk (c.cpu.regs.get .rsp - 3096#64 + 0#64 + 1600#64) 856
  rw [h.sp,work]
  congr 1
  bv_omega

theorem Nested.doubleInside (h : Nested c s) (p : Val) (hit : (BlsG2Double.X86_64.stackRegion s).Contains p) :
    (childStack c.cpu).Contains p := by
  rw [h.doubleStack] at hit
  exact slice_inside _ _ _ c.childStack_valid (by change _ ≤ 2464; decide) (by decide) p hit

def DoubleReady.resources (h : DoubleReady c s q) : BlsG2Double.X86_64.Resources (doubleBase base) := by
  have src : (BlsG2Double.X86_64.layout s).source = Slot.acc.addr c.cpu := h.left
  have out : (BlsG2Double.X86_64.layout s).destination = Slot.result.addr c.cpu := h.target
  have inside (p : Val) (hit : (BlsG2Double.X86_64.stackRegion s).Contains p) :=
    c.childStack_inside p (h.toNested.doubleInside p hit)
  have link : BlsG2Double.X86_64.linkRegion s = childLink c.cpu := h.toNested.linkRegion
  have anchor : s.rip = (doubleAnchor c.cpu).rip := by
    rw [h.pc]
    simp only [doubleAnchor,addAnchor,BlsG2Add.X86_64.doubleAnchor,c.pc,double_location]
  have addr (i : BlsG2Double.X86_64.Image) : i.addr s = (FullImage.child (.child i)).addr c.cpu := double_image_addr anchor i
  have loc (i : BlsG2Double.X86_64.Image) : BlsG2Double.X86_64.imageRegion s i = imageRegion c.cpu (.child (.child i)) := by
    unfold BlsG2Double.X86_64.imageRegion
    rw [addr i]
    rfl
  have pool : BlsG2Double.X86_64.poolRegion (doubleBase base) = poolRegion base := by
    rw [← double_location]; rfl
  have table (op : BlsFp2MulStandard.Operation) : BlsG2Double.X86_64.arithmeticPool (doubleBase base) op =
      arithmeticPool base op := by
    rw [← double_location]; rfl
  refine {
    cpu := s, authority := c.authority, pc := h.pc, live := h.live
    code := fun i => by rw [addr]; exact h.toCurrent.images (.child (.child i))
    executeCode := fun i => by rw [addr]; exact c.executeCode (.child (.child i))
    codeExtent := fun i => by rw [loc]; exact c.codeExtent (.child (.child i))
    stackValid := by
      rw [h.toNested.doubleStack]
      exact slice_valid _ _ _ c.childStack_valid (by change _ ≤ 2464; decide) (by decide)
    linkValid := by rw [link]; exact c.childLink_valid
    stackLink := by
      rw [link,h.toNested.doubleStack,link_slice]
      exact slices_disjoint _ 1600 856 2456 8 c.childStack_valid (by decide) (by change _ ≤ 2464; decide) (by decide) (by decide)
    readLink := by
      rw [link]
      exact fun p hit => c.readStack p (c.childStack_inside p (c.childLink_inside p hit))
    outLink := by
      rw [out,link]
      exact fun p hit => c.child_slot Slot.result p ⟨c.childLink_inside p hit.2,hit.1⟩
    returnCanonical := h.link
    alignedStack := h.toNested.aligned
    outputValid := by rw [out]; exact c.valid Slot.result
    alignedOutput := by rw [out]; exact c.aligned_slot Slot.result
    stackOutput := by
      rw [out]
      exact fun p hit => c.child_slot Slot.result p ⟨h.toNested.doubleInside p hit.1,hit.2⟩
    stackCode := fun i p hit => c.stackCode (.child (.child i)) p ⟨inside p hit.1,loc i ▸ hit.2⟩
    outCode := fun i => by rw [loc i,out]; exact c.slot_away Slot.result (c.outCode (.child (.child i))) (c.stackCode (.child (.child i)))
    stackPool := by rw [pool]; exact fun p hit => c.stackPool p ⟨inside p hit.1,hit.2⟩
    outPool := by rw [pool,out]; exact c.slot_away Slot.result c.outPool c.stackPool
    poolValid := by rw [pool]; exact c.poolValid
    readPool := by rw [pool]; exact c.readPool
    arithmeticValid := fun op => by rw [table]; exact c.arithmeticValid op
    stackArithmetic := fun op => by rw [table]; exact fun p hit => c.stackArithmetic op p ⟨inside p hit.1,hit.2⟩
    outArithmetic := fun op => by rw [table,out]; exact c.slot_away Slot.result (c.outArithmetic op) (c.stackArithmetic op)
    readArithmetic := fun op => by rw [table]; exact c.readArithmetic op
    arithmeticModulus := fun op => by rw [table]; exact h.toCurrent.context.arithmetic op
    modulusMatches := by rw [pool]; exact h.toCurrent.context.modulus
    inverseMatches := by rw [pool]; exact h.toCurrent.context.inverse
    readStack := fun p hit => c.readStack p (inside p hit)
    writeStack := fun p hit => c.writeStack p (inside p hit)
    writeOutput := by rw [out]; exact c.slot_write Slot.result
    calleeCanonical := c.doubleCallee
    resumeCanonical := c.doubleResume
    sourceValid := by rw [src]; exact c.acc_valid
    aliases := by rw [out,src]; exact c.apart .result .acc (by decide)
    stackSource := by rw [src]; exact fun p hit => c.childStack_acc p ⟨h.toNested.doubleInside p hit.1,hit.2⟩
    readSource := by rw [src]; exact c.slot_read .acc
    alignedSource := by rw [src]; exact c.aligned_slot .acc
    canonicalInput := by
      intro i
      unfold BlsG2Double.inputValue BlsG2Double.inputSlot
      rw [src]
      exact h.x.canonical i }

#print axioms DoubleReady.resources
end Crypto.BlsG2Mul.Standard.X86_64
