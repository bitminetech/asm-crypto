import Proofs.BlsMiller.ARMCall
import Proofs.BlsFp2MulFpStandard.ARMEqual
import Proofs.BlsFp2MulFpStandard.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1100000

namespace Crypto.BlsMiller.ARM64.scale

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp2MulFpStandard.ARM64 (wrapper scalar stack left right dst lane wrapperRegion scalarRegion pool finish
    values memInput scalarInput coefficient run output_value result_state preserved outside_result Routes paired_trace)
open Arm64 (State)

private theorem lanes (r : Region) :
    (lane r false).base = r.base ∧ (lane r true).base = r.base + 48#64 := by
  simp [lane, Crypto.HMACSHA256.regionSlice, Crypto.BlsFp2MulFpStandard.ARM64.offset]

variable {base : Word} {s t : State} {l : Layout} {own : Nat} {lhs rhs resultSlot : Slot} {k : Bool}

def operation (high : Bool) : BlsMiller.Op := if high then .scaleY else .scaleX

theorem same_target (k high : Bool) (base : Word) :
    anchor k base (operation high) = anchor k base .scaleX := by
  cases high
  · rfl
  · exact scale_anchor _ _

variable {high : Bool}

def invocation (c : Call k base l own s ⟨operation high,lhs,rhs,resultSlot⟩) :
    BlsFp2MulFpStandard.ARM64.Call (anchor k base .scaleX) := by
  have b := c.ctx.bounds
  have v := b.space.valid
  have leftArea : left s = l.slot lhs := by
    unfold left
    rw [show s.readReg64 .x0 = (l.slot lhs).base from c.first]
    rfl
  have rightArea : right s = scalarSlot l high := by
    unfold right
    rw [show s.readReg64 .x1 = (scalarSlot l high).base by
      cases high
      · simpa [scalarSlot,BlsFp12Conjugate.slice,Layout.scalar] using
          (show s.readReg64 .x1 = l.p from c.secondArg)
      · exact c.secondArg]
    rfl
  have outArea : dst s = l.slot resultSlot := by
    unfold dst
    rw [show s.readReg64 .x2 = (l.slot resultSlot).base from (by cases high <;> exact c.output)]
    rfl
  have stackEq : stack s = below l 80 0 := c.frame 80
  have room : 80 + 0 ≤ l.spill.bytes := Nat.le_trans (by decide) b.room
  have fixed := b.squareFixed .multiply
  have cert := scaleX_table k base
  have aligned : (pool (anchor k base .scaleX)).base.toNat % 8 = 0 := by
    rw [cert]
    change (anchor k base .square + BitVec.ofInt 64 BlsFp2SquareStandard.Image.arm64MulDelta +
      BitVec.ofNat 64 BlsFpMul.Standard.arm64ModulusOffset).toNat % 8 = 0
    simp only [anchor,BitVec.add_assoc]
    exact aligned_offset base _ b.alignedBase (by cases k <;> decide +kernel)
  refine {
    cpu := s
    pc := c.pc.trans (same_target _ _ _)
    live := c.live
    wrapperLoaded := c.ctx.code (.scale .wrapper)
    scalarLoaded := c.ctx.code (.scale .scalar)
    alignedCode := c.target .scaleX
    alignedReturn := c.link
    alignedSP := c.sp
    alignedLeft := by rw [leftArea]; exact b.aligned.slot lhs
    alignedRight := by rw [rightArea]; exact b.aligned.component high
    alignedOut := by rw [outArea]; exact b.aligned.slot resultSlot
    alignedPool := aligned
    wrapperExtent := b.codeValid (.scale .wrapper)
    scalarExtent := b.codeValid (.scale .scalar)
    stackExtent := by rw [stackEq]; exact b.space.below_valid room (by decide)
    stackNoWrap := by rw [c.stack]; exact b.space.room room
    leftExtent := by rw [leftArea]; exact Layout.slot_valid v c.ports.left
    rightExtent := by rw [rightArea]; exact scalar_fits v high
    dstExtent := by rw [outArea]; exact Layout.slot_valid v c.ports.output
    poolExtent := by rw [cert]; exact b.squareValid .multiply
    outputLeft := by rw [outArea,leftArea]; exact c.ports.leftSep
    outputRight := by rw [outArea,rightArea]; exact c.ports.scalarSep high
    outputWrapper := by rw [outArea]; exact c.fixed (b.codeFixed (.scale .wrapper))
    outputScalar := by rw [outArea]; exact c.fixed (b.codeFixed (.scale .scalar))
    outputPool := by rw [outArea,cert]; exact c.fixed fixed
    stackLeft := by rw [stackEq,leftArea]; exact b.space.below_slot room (by decide) c.ports.left
    stackRight := by rw [stackEq,rightArea]; exact b.space.below_scalar room (by decide) high
    stackDst := by rw [stackEq,outArea]; exact b.space.below_slot room (by decide) c.ports.output
    stackWrapper := by rw [stackEq]; exact b.space.below_fixed room (by decide) (b.codeFixed (.scale .wrapper))
    stackScalar := by rw [stackEq]; exact b.space.below_fixed room (by decide) (b.codeFixed (.scale .scalar))
    stackPool := by rw [stackEq,cert]; exact b.space.below_fixed room (by decide) fixed
    readLeft := by rw [leftArea]; exact c.ctx.memory.read_slot c.ports.left c.leftRead
    readRight := by rw [rightArea]; exact c.ctx.memory.read_scalar high
    readPool := by rw [cert]; exact c.ctx.readSquare .multiply
    readFrame := by rw [stackEq]; exact (c.ctx.memory.below room (by decide)).1
    writeFrame := by rw [stackEq]; exact (c.ctx.memory.below room (by decide)).2
    writeOut := by rw [outArea]; exact c.ctx.memory.write_slot c.ports.output c.ports.writable
    modulusMatches := by rw [cert]; exact c.ctx.squareModulus .multiply
    canonicalLeft := ?_
    inverseMatches := by rw [cert]; exact c.ctx.squareInverse
    canonicalRight := ?_
  }
  · intro hi
    cases hi
    · rw [(lanes _).1,leftArea]; exact c.operands.left.1
    · rw [(lanes _).2,leftArea]; exact c.operands.left.2
  · rw [rightArea]
    cases high
    · simp only [scalarSlot,BlsFp12Conjugate.slice,Layout.scalar,Bool.false_eq_true,if_false,
        BitVec.add_zero]
      exact c.operands.scalar.1
    · exact c.operands.scalar.2

theorem execution (c : Call k base l own s ⟨operation high,lhs,rhs,resultSlot⟩) :
    ∃ r : Routes (invocation c), Returns k base l s ⟨operation high,lhs,rhs,resultSlot⟩ r.observations
      (finish (anchor k base .scaleX) s) := by
  let child := invocation c
  have cpu : child.cpu = s := rfl
  let out := finish (anchor k base .scaleX) s
  obtain ⟨routes,path⟩ := run child
  obtain ⟨live,returned,stack,_⟩ := result_state child routes.lowReady routes.highReady
  refine ⟨routes,lift_scale path,c.ports.effect ?_ ?_,returned,live,stack,
    keep_platform (preserved child routes.lowReady routes.highReady)⟩
  · have dstReg : s.readReg64 .x2 = (l.slot resultSlot).base := by cases high <;> exact c.output
    have leftReg : s.readReg64 .x0 = (l.slot lhs).base := c.first
    have rightReg : s.readReg64 .x1 = (if high then l.p + 48#64 else l.p) := by
      cases high <;> exact c.secondArg
    have underlying : values out.mem (dst s) =
        BlsFp2MulFp.reference (memInput s) (scalarInput s) := by
      have val (hi : Bool) := output_value child routes.lowReady routes.highReady hi
      simp only [cpu,coefficient] at val
      simp only [values,BlsFp2MulFp.reference,memInput,scalarInput,BlsFpNeg.ofLE_words]
      exact Prod.ext (val false) (val true)
    unfold values memInput scalarInput at underlying
    rw [(lanes _).1,(lanes _).2,(lanes _).1,(lanes _).2] at underlying
    simp only [dst,left,right,dstReg,leftReg,rightReg] at underlying
    cases high <;> exact underlying
  · intro p noSpill noOut
    apply outside_result child routes.lowReady routes.highReady p
    · have dstReg : s.readReg64 .x2 = (l.slot resultSlot).base := by cases high <;> exact c.output
      intro hit
      exact noOut (by simpa only [dst,cpu,dstReg] using hit)
    · intro hit
      have region : BlsFp2MulFpStandard.ARM64.stack child.cpu = below l 80 0 := c.frame 80
      rw [region] at hit
      exact noSpill (c.ctx.bounds.space.below_spill
        (Nat.le_trans (by decide) c.ctx.bounds.room) (by decide) p hit)

theorem events (a : Call k base l own s ⟨operation high,lhs,rhs,resultSlot⟩) (b : Call k base l own t ⟨operation high,lhs,rhs,resultSlot⟩)
    (r : Routes (invocation a)) (q : Routes (invocation b)) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    r.observations = q.observations := by
  apply paired_trace r q
  refine ⟨a.pc.trans b.pc.symm,a.stack.trans b.stack.symm,?_⟩
  intro reg seen
  change reg ∈ [0#5,1#5,2#5,30#5] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · exact a.first.trans b.first.symm
  · exact a.secondArg.trans b.secondArg.symm
  · cases high <;> exact a.output.trans b.output.symm
  · exact lr

#print axioms invocation

#print axioms same_target
#print axioms execution
#print axioms events

end Crypto.BlsMiller.ARM64.scale
