import Proofs.BlsMiller.ARMCall
import Proofs.BlsMiller.ARMNegNative
import Proofs.BlsFp2NegStandard.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1050000
namespace Crypto.BlsMiller.ARM64.neg

open Crypto.Poly1305 (Word)
open Crypto.BlsFp2NegStandard.ARM64 (AmbientInvocation leftAddr resultAddr fieldRegion
  modulusRegion execute code public_trace)
open Crypto.BlsG2Double (representative bytes_value)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.Poly1305.ARM64 (Replay)
open Arm64 (State)

variable {k : Bool} {base : Word} {s t : State} {l : Layout} {own : Nat} {lhs rhs dest : Slot}

def invocation (c : Call k base l own s ⟨.neg,lhs,rhs,dest⟩) :
    AmbientInvocation (anchor k base .neg) := by
  have b := c.ctx.bounds
  have v := b.space.valid
  have x : leftAddr s = (l.slot lhs).base := c.first
  have y : resultAddr s = (l.slot dest).base := c.output
  have src : fieldRegion (leftAddr s) = l.slot lhs := by rw [x]; rfl
  have dst : fieldRegion (resultAddr s) = l.slot dest := by rw [y]; rfl
  exact {
    cpu := s
    pc := c.pc
    live := c.live
    code := c.ctx.code .neg
    codeExtent := b.codeValid .neg
    constantsExtent := b.negValid
    constantsMatch := c.ctx.neg
    leftValid := by rw [x]; exact c.operands.left
    resultExtent := by rw [dst]; exact Layout.slot_valid v c.ports.output
    leftExtent := by rw [src]; exact Layout.slot_valid v c.ports.left
    leftDisjoint := by rw [dst,src]; exact c.ports.leftSep
    codeDisjoint := by rw [dst]; exact c.fixed (b.codeFixed .neg)
    constantsDisjoint := by rw [dst]; exact c.fixed b.negFixed
    alignedResult := by rw [y]; exact b.aligned.slot dest
    alignedLeft := by rw [x]; exact b.aligned.slot lhs
    alignedConstants := by
      simp only [modulusRegion,anchor,BitVec.add_assoc]
      exact aligned_offset base _ b.alignedBase (by cases k <;> decide +kernel)
    alignedStack := c.sp
    alignedReturn := c.link
    readLeft := by rw [src]; exact c.ctx.memory.read_slot c.ports.left c.leftRead
    readConstants := c.ctx.readNeg
    writeResult := by rw [dst]; exact c.ctx.memory.write_slot c.ports.output c.ports.writable
  }

attribute [local irreducible] Crypto.BlsFp2NegStandard.ARM64.execute

theorem execution (c : Call k base l own s ⟨.neg,lhs,rhs,dest⟩) :
    ∃ es, Returns k base l s ⟨.neg,lhs,rhs,dest⟩ es (Crypto.BlsFp2NegStandard.ARM64.execute s) ∧
      Replay (program k base .neg) s code es (Crypto.BlsFp2NegStandard.ARM64.execute s) := by
  obtain ⟨es,path,_,facts⟩ := NegNative.verified (invocation c)
  have x : leftAddr s = (l.slot lhs).base := c.first
  have y : resultAddr s = (l.slot dest).base := c.output
  refine ⟨es,⟨replay_neg path (by decide +kernel),c.ports.effect ?_ ?_,facts.ret,facts.running,
    facts.stack,keep_platform facts.saved⟩,path⟩
  · have h := facts.value
    change (readFp2 (Crypto.BlsFp2NegStandard.ARM64.execute s).mem (resultAddr s)).values =
      BlsFp2NegStandard.reference (readFp2 s.mem (leftAddr s)).bytes at h
    rw [x,y] at h
    exact h
  · intro p _ away
    apply facts.frame p
    change ¬(fieldRegion (resultAddr s)).Contains p
    rw [y]
    exact away

theorem events {es fs : Trace} (a : Call k base l own s ⟨.neg,lhs,rhs,dest⟩)
    (b : Call k base l own t ⟨.neg,lhs,rhs,dest⟩)
    (one : Replay (program k base .neg) s code es (Crypto.BlsFp2NegStandard.ARM64.execute s))
    (two : Replay (program k base .neg) t code fs (Crypto.BlsFp2NegStandard.ARM64.execute t))
    (link : s.readReg64 .lr = t.readReg64 .lr) : es = fs := by
  apply public_trace one two
  refine ⟨a.pc.trans b.pc.symm,a.stack.trans b.stack.symm,?_⟩
  intro r member
  simp [BlsFpNeg.ARM64.publicArgs] at member
  rcases member with rfl | rfl | rfl
  exacts [a.first.trans b.first.symm,a.output.trans b.output.symm,link]

#print axioms invocation

#print axioms execution
#print axioms events

end Crypto.BlsMiller.ARM64.neg
