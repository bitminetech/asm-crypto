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

structure AddReady (c : Invocation base) (s : Cpu) (src dst : Slot) (q r : G2) extends Nested c s where
  pc : s.rip = addBase base
  left : s.regs.get .rdi = src.addr c.cpu
  right : s.regs.get .rsi = Slot.selected.addr c.cpu
  target : s.regs.get .rdx = dst.addr c.cpu
  different : dst ≠ src
  other : dst ≠ .selected
  x : Holds (byteView s.mem) (src.addr c.cpu) q
  y : Holds (byteView s.mem) (Slot.selected.addr c.cpu) r

theorem Nested.addStack (h : Nested c s) :
    BlsG2Add.X86_64.stackRegion s = slice (childStack c.cpu) 0 2456 := by
  change Region.mk (s.regs.get .rsp - 2456#64) 2456 =
    Region.mk (c.cpu.regs.get .rsp - 3096#64 + 0#64 + 0#64) 2456
  rw [h.sp,work]
  congr 1
  bv_omega

theorem Nested.addInside (h : Nested c s) (p : Val) (hit : (BlsG2Add.X86_64.stackRegion s).Contains p) :
    (childStack c.cpu).Contains p := by
  rw [h.addStack] at hit
  exact slice_inside _ _ _ c.childStack_valid (by change _ ≤ 2464; decide) (by decide) p hit

def AddReady.resources (h : AddReady c s src dst q r) : BlsG2Add.X86_64.Resources (addBase base) := by
  let input (b : Bool) := if b then Slot.selected else src
  have inputs (b : Bool) :
      BlsG2Add.source (BlsG2Add.X86_64.layout s) b = (input b).addr c.cpu := by
    cases b
    · exact h.left
    · exact h.right
  have out : (BlsG2Add.X86_64.layout s).destination = dst.addr c.cpu := h.target
  have sep (b : Bool) : dst ≠ input b := by cases b; exact h.different; exact h.other
  have inside (p : Val) (hit : (BlsG2Add.X86_64.stackRegion s).Contains p) :=
    c.childStack_inside p (h.toNested.addInside p hit)
  have link : BlsG2Add.X86_64.linkRegion s = childLink c.cpu := h.toNested.linkRegion
  have anchor : s.rip = (addAnchor c.cpu).rip := by
    rw [h.pc]
    simp only [addAnchor,addAnchor,BlsG2Add.X86_64.doubleAnchor,c.pc,double_location]
  have addr (i : BlsG2Add.X86_64.Image) : i.addr s = (FullImage.child i).addr c.cpu := add_image_addr anchor i
  have loc (i : BlsG2Add.X86_64.Image) : BlsG2Add.X86_64.imageRegion s i = imageRegion c.cpu (.child i) := by
    unfold BlsG2Add.X86_64.imageRegion
    rw [addr i]
    rfl
  have pool : BlsG2Add.X86_64.poolRegion (addBase base) = poolRegion base := by
    rfl
  have table (op : BlsFp2MulStandard.Operation) : BlsG2Add.X86_64.arithmeticPool (addBase base) op =
      arithmeticPool base op := by
    rfl
  refine {
    cpu := s, authority := c.authority, pc := h.pc, live := h.live
    code := fun i => by rw [addr]; exact h.toCurrent.images (.child i)
    executeCode := fun i => by rw [addr]; exact c.executeCode (.child i)
    codeExtent := fun i => by rw [loc]; exact c.codeExtent (.child i)
    stackValid := by
      rw [h.toNested.addStack]
      exact slice_valid _ _ _ c.childStack_valid (by change _ ≤ 2464; decide) (by decide)
    linkValid := by rw [link]; exact c.childLink_valid
    stackLink := by
      rw [link,h.toNested.addStack,link_slice]
      exact slices_disjoint _ 0 2456 2456 8 c.childStack_valid (by decide) (by change _ ≤ 2464; decide) (by decide) (by decide)
    readLink := by
      rw [link]
      exact fun p hit => c.readStack p (c.childStack_inside p (c.childLink_inside p hit))
    outLink := by
      rw [out,link]
      exact fun p hit => c.child_slot dst p ⟨c.childLink_inside p hit.2,hit.1⟩
    returnCanonical := h.link
    alignedStack := h.toNested.aligned
    outputValid := by rw [out]; exact c.valid dst
    alignedOutput := by rw [out]; exact c.aligned_slot dst
    stackOutput := by
      rw [out]
      exact fun p hit => c.child_slot dst p ⟨h.toNested.addInside p hit.1,hit.2⟩
    stackCode := fun i p hit => c.stackCode (.child i) p ⟨inside p hit.1,loc i ▸ hit.2⟩
    outCode := fun i => by rw [loc i,out]; exact c.slot_away dst (c.outCode (.child i)) (c.stackCode (.child i))
    stackPool := by rw [pool]; exact fun p hit => c.stackPool p ⟨inside p hit.1,hit.2⟩
    outPool := by rw [pool,out]; exact c.slot_away dst c.outPool c.stackPool
    poolValid := by rw [pool]; exact c.poolValid
    readPool := by rw [pool]; exact c.readPool
    arithmeticValid := fun op => by rw [table]; exact c.arithmeticValid op
    stackArithmetic := fun op => by rw [table]; exact fun p hit => c.stackArithmetic op p ⟨inside p hit.1,hit.2⟩
    outArithmetic := fun op => by rw [table,out]; exact c.slot_away dst (c.outArithmetic op) (c.stackArithmetic op)
    readArithmetic := fun op => by rw [table]; exact c.readArithmetic op
    arithmeticModulus := fun op => by rw [table]; exact h.toCurrent.context.arithmetic op
    modulusMatches := by rw [pool]; exact h.toCurrent.context.modulus
    inverseMatches := by rw [pool]; exact h.toCurrent.context.inverse
    readStack := fun p hit => c.readStack p (inside p hit)
    writeStack := fun p hit => c.writeStack p (inside p hit)
    writeOutput := by rw [out]; exact c.slot_write dst
    calleeCanonical := c.addCallee
    resumeCanonical := c.addResume
    sourceValid := fun b => by rw [inputs]; exact c.valid (input b)
    disjoint := fun b => by rw [inputs,out]; exact c.apart dst _ (sep b)
    stackSource := fun b => by
      rw [inputs]
      exact fun p hit => c.child_slot (input b) p ⟨h.toNested.addInside p hit.1,hit.2⟩
    readSource := fun b => by rw [inputs]; exact c.slot_read (input b)
    alignedSource := fun b => by rw [inputs]; exact c.aligned_slot _
    canonicalInput := by
      intro b i
      unfold BlsG2Add.inputValue BlsG2Add.inputSlot
      rw [inputs]
      cases b
      · exact h.x.canonical i
      · exact h.y.canonical i
    doubleCanonical := by rw [double_location]; exact c.doubleCanonical
    doubleReturnCanonical := c.addDoubleReturn
    oneValid := c.oneValid
    stackOne := fun p hit => c.stackOne p ⟨inside p hit.1,hit.2⟩
    outOne := by rw [out]; exact c.slot_away dst c.outOne c.stackOne
    readOne := c.readOne
    oneMatches := h.toCurrent.one }

#print axioms AddReady.resources
end Crypto.BlsG2Mul.Standard.X86_64
