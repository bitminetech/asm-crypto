import Proofs.BlsG2MulNegX.X86Entry
import Proofs.BlsG2MulNegX.X86Children

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 4300000
namespace Crypto.BlsG2MulNegX.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace called add_image_addr)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2MulNegXImage
open Crypto.BlsG2Mul (Holds)

variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c d : Invocation base} {s u : Cpu}

structure MulReady (c : Invocation base) (s : Cpu) extends Nested c s where
  pc : s.rip = mulBase base
  ret : s.mem.readSize .q (s.regs.get .rsp) = base+35#64
  src : BlsG2Mul.Standard.X86_64.point s = point c.cpu
  key : BlsG2Mul.Standard.X86_64.scalarPtr s = parameter base
  dst : BlsG2Mul.Standard.X86_64.output s = pos c.cpu
  pos : s.regs.get .rbx = X86_64.pos c.cpu
  neg : s.regs.get .rbp = X86_64.neg c.cpu

theorem Began.enter (a : Began c s) :
    Path c.cpu c.authority s (mulEvents s) (first base s) ∧ MulReady c (first base s) := by
  have path := mul_site _ a.pc a.live c.mulTarget a.toCurrent.code ⟨c.access.code,c.wx⟩ a.toActive.writable
  have m := args_effect s a.live
  have sp : (first base s).regs.get .rsp = s.regs.get .rsp-8#64 := by
    rw [first,called,Regs.get_set_same,m.stack]
  have memory : (first base s).mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) (base+35#64) := by
    simp only [first,called,m.memory,m.stack]
  obtain ⟨inner,link⟩ := a.toActive.nested _ (u := first base s) m.live sp memory
  have scalar : (execute arguments s).regs.get .rsi = parameter base := by
    rw [m.key,a.pc,BitVec.add_assoc];rfl
  refine ⟨Path.wrapper (c := c) path,inner,rfl,link,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [BlsG2Mul.Standard.X86_64.point,BlsG2Mul.Standard.X86_64.scalarPtr,
    BlsG2Mul.Standard.X86_64.output,first,called,Regs.get_set_ne,m.src,m.dst,m.pos,m.neg,scalar,a.src,a.dst,a.other]

theorem mul_addr {a b : Cpu} (rip : a.rip = b.rip) (i : BlsG2Mul.Standard.X86_64.FullImage) :
    i.addr a = i.addr b := by
  cases i
  · exact rip
  · apply add_image_addr
    simp only [BlsG2Mul.Standard.X86_64.addAnchor,rip]

namespace MulReady

theorem stack (h : MulReady c s) :
    BlsG2Mul.Standard.X86_64.stackRegion s = slice (stackRegion c.cpu) 0 2616 := by
  change Region.mk (s.regs.get .rsp-2616#64) 2616 =
    Region.mk (c.cpu.regs.get .rsp-2680#64+0#64) 2616
  rw [h.sp,activeStack,BitVec.sub_sub,BitVec.sub_sub,BitVec.add_zero];rfl

theorem inside (h : MulReady c s) (p : Val) (hit : (BlsG2Mul.Standard.X86_64.stackRegion s).Contains p) :
    (stackRegion c.cpu).Contains p := by
  rw [h.stack] at hit
  exact slice_inside _ 0 2616 (c.destValid .stack) (by change _ ≤ 2680;decide) (by decide) p hit

theorem away (h : MulReady c s) : (BlsG2Mul.Standard.X86_64.stackRegion s).Disjoint (entrySaved c.cpu) := by
  rw [h.stack,saved_eq]
  exact slices_disjoint _ 0 2616 2632 48 (c.destValid .stack) (by decide)
    (by change _ ≤ 2680;decide) (by decide) (by decide)

def resources (h : MulReady c s) : BlsG2Mul.Standard.X86_64.Resources (mulBase base) := by
  have anchor : s.rip = (mulAnchor c.cpu).rip := by simp only [h.pc,mulAnchor,c.pc]
  have addr (i : BlsG2Mul.Standard.X86_64.FullImage) : i.addr s = (FullImage.child i).addr c.cpu := mul_addr anchor i
  have loc (i : BlsG2Mul.Standard.X86_64.FullImage) :
      BlsG2Mul.Standard.X86_64.imageRegion s i = imageRegion c.cpu (.child i) := by
    unfold BlsG2Mul.Standard.X86_64.imageRegion
    rw [addr]
    rfl
  have link : BlsG2Mul.Standard.X86_64.linkRegion s = childLink c.cpu := by
    change Region.mk (s.regs.get .rsp) 8 = Region.mk (childLink c.cpu).base 8
    rw [h.sp,link_base]
  have scalar : BlsG2Mul.Standard.X86_64.scalarRegion s = source base c.cpu .scalar := by
    unfold BlsG2Mul.Standard.X86_64.scalarRegion
    rw [h.key];rfl
  have ctx := h.toCurrent.context
  refine {
    cpu := s
    authority := c.authority
    pc := h.pc
    live := h.live
    code := fun i => by rw [addr];exact h.toCurrent.images (.child i)
    executeCode := fun i => by rw [addr];exact c.executeCode (.child i)
    codeExtent := fun i => by rw [loc];exact c.codeExtent (.child i)
    stackValid := by rw [h.stack];exact slice_valid _ _ _ (c.destValid .stack) (by change _ ≤ 2680;decide) (by decide)
    linkValid := by rw [link];exact c.link_valid
    stackLink := by
      rw [link,h.stack]
      exact slices_disjoint _ 0 2616 2616 8 (c.destValid .stack) (by decide)
        (by change _ ≤ 2680;decide) (by decide) (by decide)
    sourceValid := by rw [h.src];exact c.sourceValid .point
    outputValid := by rw [h.dst];exact c.destValid .pos
    poolValid := c.sourceValid (.arithmetic .multiply)
    arithmeticValid := fun op => c.sourceValid (.arithmetic op)
    stackArithmetic := fun op p a => c.immutable .stack (.arithmetic op) p ⟨h.inside p a.1,a.2⟩
    outArithmetic := by rw [h.dst];exact fun op => c.immutable .pos (.arithmetic op)
    readArithmetic := fun op => c.reads (.arithmetic op)
    arithmeticModulus := ctx.arithmetic
    stackSource := by rw [h.src];exact fun p a => c.immutable .stack .point p ⟨h.inside p a.1,a.2⟩
    stackOutput := by rw [h.dst];exact fun p a => c.disjoint .stack .pos (by decide) p ⟨h.inside p a.1,a.2⟩
    stackPool := fun p a => c.immutable .stack (.arithmetic .multiply) p ⟨h.inside p a.1,a.2⟩
    stackCode := fun i => by rw [loc];exact fun p a => c.separate .stack (.child i) p ⟨h.inside p a.1,a.2⟩
    outLink := by rw [h.dst,link];exact fun p a => c.disjoint .pos .stack (by decide) p ⟨a.1,c.link_inside p a.2⟩
    outPool := by rw [h.dst];exact c.immutable .pos (.arithmetic .multiply)
    outCode := fun i => by rw [h.dst,loc];exact c.separate .pos (.child i)
    disjoint := by rw [h.src,h.dst];exact c.immutable .pos .point
    readSource := by rw [h.src];exact c.reads .point
    readStack := fun p a => c.readDest .stack p (h.inside p a)
    readPool := c.reads (.arithmetic .multiply)
    readLink := by rw [link];exact fun p a => c.readDest .stack p (c.link_inside p a)
    writeStack := fun p a => c.writes .stack p (h.inside p a)
    writeOutput := by rw [h.dst];exact c.writes .pos
    alignedSource := by rw [h.src];exact c.alignedSource
    alignedOutput := by rw [h.dst];exact c.alignedPos
    alignedStack := h.toNested.aligned
    returnCanonical := by change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true;rw [h.ret];exact c.mulReturn
    scalarValid := by rw [scalar];exact c.sourceValid .scalar
    stackScalar := by rw [scalar];exact fun p a => c.immutable .stack .scalar p ⟨h.inside p a.1,a.2⟩
    outScalar := by rw [scalar,h.dst];exact c.immutable .pos .scalar
    readScalar := by rw [scalar];exact c.reads .scalar
    readOutput := by rw [h.dst];exact c.readDest .pos
    alignedScalar := by rw [h.key];exact c.alignedParameter
    canonicalInput := by rw [h.src];exact h.toCurrent.input.canonical
    doubleCanonical := c.doubleCanonical
    addCanonical := c.addCanonical
    afterDouble := c.afterDouble
    afterAdd := c.afterAdd
    afterFinal := c.afterFinal
    addCallee := c.addCallee
    addDoubleReturn := c.addDoubleReturn
    addResume := c.addResume
    doubleCallee := c.doubleCallee
    doubleResume := c.doubleResume
    modulusMatches := ctx.modulus
    inverseMatches := ctx.inverse
    oneValid := c.sourceValid .one
    readOne := c.reads .one
    stackOne := fun p a => c.immutable .stack .one p ⟨h.inside p a.1,a.2⟩
    outOne := by rw [h.dst];exact c.immutable .pos .one
    oneMatches := h.toCurrent.one }

end MulReady
#print axioms MulReady.resources
end Crypto.BlsG2MulNegX.X86_64
