import Proofs.BlsSimpleSwu.ARMCopyValue
import Proofs.BlsSimpleSwu.ARMExceptional

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG2Add.ARM64 (CopyReady)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced product_reduced)

variable {base : Address} {s t : State}

def candidateX (origin : State) := firstX (denominator (scaled (parameter origin)))

theorem candidate_reduced (origin : State) : reduced (candidateX origin) := by
  unfold candidateX firstX
  split <;> exact product_reduced _ _

structure FirstCopy (base : Address) (origin current : State) : Prop extends
    LocalState base origin current 384 where
  scale : read (layout base origin) current.mem (.work 1) = scaled (parameter origin)
  first : read (layout base origin) current.mem (.work 3) = candidateX origin
  x : read (layout base origin) current.mem (.work 5) = candidateX origin

theorem first_copy_ready (c : Invocation base) (h : Candidate base c.cpu s) :
    CopyReady s (s.sp + 288) (s.sp + 480) 6 := by
  rw [h.cursor.stack]
  have span (j : Fin (2*6)) : 8 * j.val + 8 ≤ 96 := by omega
  have valid := layout_valid c
  refine ⟨Operand.valid valid (.work 3), Operand.valid valid (.work 5),
    Operand.distinct valid (i := 5) (a := .work 3) (by decide), ?_, ?_⟩
  · exact fun i => caller_region_read _ _ (Operand.valid valid (.work 3)) (operand_read c h.context (.work 3))
      _ _ (span i)
  · exact fun i => caller_region_write _ _ (Operand.valid valid (.work 5))
      (fun p m => h.context.write p (c.writeFrame p (slot_inside c 5 m))) _ _ (span i)

def copySaved (i : Nat) : Bool := i == 19 || i == 20 || i == 21

theorem first_copy_step (c : Invocation base) (h : Candidate base c.cpu s) :
    ∃ out, LinkedExecution (imageAt base) s (copyCandidateEvents (base + 328) (workingStack c.cpu)) out ∧
      FirstCopy base c.cpu out := by
  let out := runDecoded (slice 328 384) s
  let l := layout base c.cpu
  have ready := first_copy_ready c h
  have done := copy_candidate s ready
  obtain ⟨_, replay, run⟩ := wrapper_segment x_copy_checked h.cursor.pc (h.context.loaded .wrapper)
    (done.live.trans h.cursor.live)
  have seen := (Crypto.BlsG2Neg.ARM64.replay_observes replay).trans (candidate_copy_events s ready)
  rw [seen,h.cursor.pc,h.cursor.stack] at run
  have saved := decoded_register_frame copySaved (slice 328 384) s (by decide +kernel)
  have keep (p : Address) (away : ¬((Operand.work 5).region l).Contains p) :
      out.mem.cells p = s.mem.cells p := by
    apply done.outside
    rw [h.cursor.stack]
    exact away
  have ext (p : Address) (away : ¬(frame c.cpu).Contains p) : out.mem.cells p = s.mem.cells p :=
    keep p (fun m => away (slot_inside c 5 m))
  have ctx := h.context.advance run
    (fun p held => ext p (fun hit => c.separated p (.inr hit) (.inl held)))
    (fun p ⟨kind, held⟩ => ext p (fun hit => c.separated p (.inr hit) (.inr (.inr ⟨kind, held⟩))))
  have other (a : Operand) (ne : Operand.work 5 ≠ a) : read l out.mem a = read l s.mem a :=
    preserves_read (layout_valid c) ne (fun q _ => keep q)
  refine ⟨out,run,⟨⟨⟨?_,done.stack.trans h.cursor.stack,(saved.regs 19 (by decide)).trans h.cursor.outputPointer,
    (saved.regs 20 (by decide)).trans h.cursor.inputPointer,(saved.regs 21 (by decide)).trans h.cursor.table,
    done.live.trans h.cursor.live⟩,ctx,?_,fun p off => (ext p off).trans (h.frame p off)⟩,
    (other (.work 1) (by decide)).trans h.scale,(other (.work 3) (by decide)).trans h.value,?_⟩⟩
  · rw [done.pc,h.cursor.pc,BitVec.add_assoc]; rfl
  · intro p held
    exact (keep p (fun m => local_disjoint c 1456 880 2336 96 (by decide) (by decide) p
      ⟨work_member c 5 m,held⟩)).trans (h.saved p held)
  · change (readFp2 out.mem (workingStack c.cpu + 480#64)).values = _
    rw [done.memory,h.cursor.stack]
    exact (congrArg BlsFp2Add.Coefficients.values (copied_first s.mem (workingStack c.cpu + 480)
      (workingStack c.cpu + 288) 12 (by decide) (by decide))).trans h.value

theorem paired_first_copy (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Candidate base a.cpu s) (hb : Candidate base b.cpu t) :
    ∃ sa sb ev, ev.length = 14 ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      FirstCopy base a.cpu sa ∧ FirstCopy base b.cpu sb := by
  obtain ⟨sa,pa,ra⟩ := first_copy_step a ha
  obtain ⟨sb,pb,rb⟩ := first_copy_step b hb
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  rw [← work] at pb
  exact ⟨sa,sb,_,rfl,pa,pb,ra,rb⟩

#print axioms candidate_reduced
#print axioms first_copy_ready
#print axioms first_copy_step
#print axioms paired_first_copy

end Crypto.BlsSimpleSwu.ARM64
