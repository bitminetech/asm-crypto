import Proofs.BlsMiller.ARMCall
import Proofs.BlsFp2AddStandard.ARMEqual
import Proofs.BlsFp2AddStandard.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1100000

namespace Crypto.BlsMiller.ARM64.add

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp2AddStandard.ARM64 (wrapper scalar frame left right dst lane wrapperRegion scalarRegion pool finish
    values memInput run output_word answer result_state preserved outside_result Routes paired_trace)
open Arm64 (State)

private theorem lanes (r : Region) :
    (lane r false).base = r.base ∧ (lane r true).base = r.base + 48#64 := by
  simp [lane, Crypto.HMACSHA256.regionSlice, Crypto.BlsFp2AddStandard.ARM64.offset]

variable {base : Word} {s t : State} {l : Layout} {own : Nat} {lhs rhs resultSlot : Slot}

def invocation (c : Call false base l own s ⟨.add,lhs,rhs,resultSlot⟩) :
    BlsFp2AddStandard.ARM64.Call (anchor false base .add) := by
  have b := c.ctx.bounds
  have v := b.space.valid
  have leftArea : left s = l.slot lhs := by
    unfold left
    rw [show s.readReg64 .x0 = (l.slot lhs).base from c.first]
    rfl
  have rightArea : right s = l.slot rhs := by
    unfold right
    rw [show s.readReg64 .x1 = (l.slot rhs).base from c.secondArg]
    rfl
  have outArea : dst s = l.slot resultSlot := by
    unfold dst
    rw [show s.readReg64 .x2 = (l.slot resultSlot).base from c.output]
    rfl
  have stack : frame s = below l 48 0 := c.frame 48
  have room : 48 + 0 ≤ l.spill.bytes := Nat.le_trans (by decide) b.room
  have fixed := b.squareFixed .add
  have cert := add_table base
  have aligned : (pool (anchor false base .add)).base.toNat % 8 = 0 := by
    rw [cert]
    change (anchor false base .square + BitVec.ofInt 64 BlsFp2SquareStandard.Image.arm64AddDelta +
      BitVec.ofNat 64 BlsFpAdd.StandardImage.arm64ModulusOffset).toNat % 8 = 0
    simp only [anchor,BitVec.add_assoc]
    exact aligned_offset base _ b.alignedBase (by decide +kernel)
  refine {
    cpu := s
    pc := c.pc
    live := c.live
    wrapperLoaded := c.ctx.code (.addition rfl .wrapper)
    scalarLoaded := c.ctx.code (.addition rfl .scalar)
    alignedCode := c.target .add
    alignedReturn := c.link
    alignedSP := c.sp
    alignedLeft := by rw [leftArea]; exact b.aligned.slot lhs
    alignedRight := by rw [rightArea]; exact b.aligned.slot rhs
    alignedOut := by rw [outArea]; exact b.aligned.slot resultSlot
    alignedPool := aligned
    wrapperExtent := b.codeValid (.addition rfl .wrapper)
    scalarExtent := b.codeValid (.addition rfl .scalar)
    stackExtent := by rw [stack]; exact b.space.below_valid room (by decide)
    stackNoWrap := by rw [c.stack]; exact b.space.room room
    leftExtent := by rw [leftArea]; exact Layout.slot_valid v c.ports.left
    rightExtent := by rw [rightArea]; exact Layout.slot_valid v c.ports.right
    dstExtent := by rw [outArea]; exact Layout.slot_valid v c.ports.output
    poolExtent := by rw [cert]; exact b.squareValid .add
    outputLeft := by rw [outArea,leftArea]; exact c.ports.leftSep
    outputRight := by rw [outArea,rightArea]; exact c.ports.rightSep
    outputWrapper := by rw [outArea]; exact c.fixed (b.codeFixed (.addition rfl .wrapper))
    outputScalar := by rw [outArea]; exact c.fixed (b.codeFixed (.addition rfl .scalar))
    outputPool := by rw [outArea,cert]; exact c.fixed fixed
    stackLeft := by rw [stack,leftArea]; exact b.space.below_slot room (by decide) c.ports.left
    stackRight := by rw [stack,rightArea]; exact b.space.below_slot room (by decide) c.ports.right
    stackDst := by rw [stack,outArea]; exact b.space.below_slot room (by decide) c.ports.output
    stackWrapper := by rw [stack]; exact b.space.below_fixed room (by decide) (b.codeFixed (.addition rfl .wrapper))
    stackScalar := by rw [stack]; exact b.space.below_fixed room (by decide) (b.codeFixed (.addition rfl .scalar))
    stackPool := by rw [stack,cert]; exact b.space.below_fixed room (by decide) fixed
    readLeft := by rw [leftArea]; exact c.ctx.memory.read_slot c.ports.left c.leftRead
    readRight := by rw [rightArea]; exact c.ctx.memory.read_slot c.ports.right c.rightRead
    readPool := by rw [cert]; exact c.ctx.readSquare .add
    readFrame := by rw [stack]; exact (c.ctx.memory.below room (by decide)).1
    writeFrame := by rw [stack]; exact (c.ctx.memory.below room (by decide)).2
    writeOut := by rw [outArea]; exact c.ctx.memory.write_slot c.ports.output c.ports.writable
    modulusMatches := by rw [cert]; exact c.ctx.squareModulus .add
    canonicalLeft := ?_
    canonicalRight := ?_
  }
  · intro hi
    cases hi
    · rw [(lanes _).1,leftArea]; exact c.operands.left.1
    · rw [(lanes _).2,leftArea]; exact c.operands.left.2
  · intro hi
    cases hi
    · rw [(lanes _).1,rightArea]; exact c.operands.right.1
    · rw [(lanes _).2,rightArea]; exact c.operands.right.2

theorem execution (c : Call false base l own s ⟨.add,lhs,rhs,resultSlot⟩) :
    ∃ r : Routes (invocation c), Returns false base l s ⟨.add,lhs,rhs,resultSlot⟩ r.observations
      (finish (anchor false base .add) s) := by
  let child := invocation c
  have cpu : child.cpu = s := rfl
  let out := finish (anchor false base .add) s
  obtain ⟨routes,path⟩ := run child
  obtain ⟨live,returned,stack,_⟩ := result_state child routes.lowReady routes.highReady
  refine ⟨routes,lift_addition rfl path,c.ports.effect ?_ ?_,returned,live,stack,
    keep_platform (preserved child routes.lowReady routes.highReady)⟩
  · have dstReg : s.readReg64 .x2 = (l.slot resultSlot).base := c.output
    have leftReg : s.readReg64 .x0 = (l.slot lhs).base := c.first
    have rightReg : s.readReg64 .x1 = (l.slot rhs).base := c.secondArg
    have underlying : values out.mem (dst s) =
        Crypto.BlsFp2Add.reference (memInput left s) (memInput right s) := by
      have laneValue (hi : Bool) := congrArg Crypto.BlsFpNeg.Words.value
        (output_word child routes.lowReady routes.highReady hi)
      apply Prod.ext
      · exact (laneValue false).trans (Crypto.BlsFpAdd.residues_reference _ _
          (child.canonicalLeft false) (child.canonicalRight false))
      · exact (laneValue true).trans (Crypto.BlsFpAdd.residues_reference _ _
          (child.canonicalLeft true) (child.canonicalRight true))
    unfold values memInput at underlying
    rw [(lanes _).1, (lanes _).2, (lanes _).1, (lanes _).2, (lanes _).1, (lanes _).2] at underlying
    simp only [dst,left,right,dstReg,leftReg,rightReg] at underlying
    exact underlying
  · intro p noSpill noOut
    apply outside_result child routes.lowReady routes.highReady p
    · have dstReg : s.readReg64 .x2 = (l.slot resultSlot).base := c.output
      intro hit
      exact noOut (by simpa only [dst,cpu,dstReg] using hit)
    · intro hit
      have region : frame child.cpu = below l 48 0 := c.frame 48
      rw [region] at hit
      exact noSpill (c.ctx.bounds.space.below_spill
        (Nat.le_trans (by decide) c.ctx.bounds.room) (by decide) p hit)

theorem events (a : Call false base l own s ⟨.add,lhs,rhs,resultSlot⟩) (b : Call false base l own t ⟨.add,lhs,rhs,resultSlot⟩)
    (r : Routes (invocation a)) (q : Routes (invocation b)) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    r.observations = q.observations := by
  apply paired_trace r q
  refine ⟨a.pc.trans b.pc.symm,a.stack.trans b.stack.symm,?_⟩
  intro reg seen
  change reg ∈ [0#5,1#5,2#5,30#5] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  exacts [a.first.trans b.first.symm,a.secondArg.trans b.secondArg.symm,a.output.trans b.output.symm,lr]

#print axioms invocation

#print axioms execution
#print axioms events

end Crypto.BlsMiller.ARM64.add
