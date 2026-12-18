import Proofs.BlsSimpleSwu.ARMThroughSign
import Proofs.BlsSimpleSwu.ARMEmit
import Proofs.BlsSimpleSwu.ARMCompareSign

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded caller_region_read InstructionObservation caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

variable {base : Address} {s t : State} {x y : Value}

structure Published (base : Address) (origin current : State) (x y : Value) (off : Nat) : Prop extends
    OutputState base origin current off where
  point : readPoint current.mem (output origin).base = (x,y)
  root : read (layout base origin) current.mem (.work 6) = y
  valid : BlsFp6Mul.reduced y
  value : plan (parameter origin) = picked (parameter origin) x y

def matched (origin : State) (y : Value) := sign (parameter origin) == sign y

theorem preserve_sign (c : Invocation base) (h : OutputOnly c.cpu s t) (b : Bool) :
    t.mem.read64 (signArea c.cpu b).base = s.mem.read64 (signArea c.cpu b).base := by
  apply read64_eq_of_cells
  intro i
  apply h.inFrame c
  exact local_inside c _ _ ((sign_bound b).trans (by decide))
    (caller_region_contains_offset _ (sign_valid c b) i.val i.isLt)

theorem publish (c : Invocation base) (h : SignedPoint base c.cpu s x y) :
    ∃ out, LinkedExecution (imageAt base) s
      (pointCopyEvents (base + 480) (workingStack c.cpu) (output c.cpu).base) out ∧
      Published base c.cpu out x y 584 ∧ signBranch out = matched c.cpu y := by
  obtain ⟨out,path,post,keep,point⟩ := emit_point c h.toLocalState
  rw [h.xValue,h.yValue] at point
  refine ⟨out,path,⟨post,point,(keep.work c 6).trans h.yValue,h.valid,h.value⟩,?_⟩
  have low := (preserve_sign c keep false).trans h.signU
  have high := (preserve_sign c keep true).trans h.signY
  rw [signArea,scratch_base] at low high
  rw [signBranch,post.cursor.stack]
  exact congrArg₂ (fun a b : Address => a == b) low high

def orientOffset (matched : Bool) : Nat := if matched then 612 else 600

theorem compare_point (c : Invocation base) (h : Published base c.cpu s x y 584)
    (direction : signBranch s = matched c.cpu y) :
    ∃ out, LinkedExecution (imageAt base) s (signCompareEvents (base + 584) (workingStack c.cpu) (matched c.cpu y)) out ∧
      Published base c.cpu out x y (orientOffset (matched c.cpu y)) := by
  let out := runDecoded compareSign s
  have read (b : Bool) : s.mem.canRead (s.sp + BitVec.ofNat 64 (signOffset b)) 8 = true := by
    have grant := caller_region_read _ _ (sign_valid c b)
      (fun p m => h.context.read p (c.readFrame p (local_inside c _ _ ((sign_bound b).trans (by decide)) m)))
      0 8 (by change 8 ≤ 8; decide)
    rw [signArea,scratch_base,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at grant
    rw [h.cursor.stack]
    exact grant
  have done := compare_sign s (read false) (read true)
  obtain ⟨_,replay,run⟩ := wrapper_segment sign_checked h.cursor.pc (h.context.loaded .wrapper)
    (done.live.trans h.cursor.live)
  have seen := (Crypto.BlsG2Neg.ARM64.replay_observes replay).trans (sign_compare_events s (read false) (read true))
  rw [seen,direction,h.cursor.pc,h.cursor.stack] at run
  have keep (p : Address) := congrArg (fun m : Arm64.Memory => m.cells p) done.memory
  refine ⟨out,run,⟨⟨⟨?_,done.stack.trans h.cursor.stack,done.output.trans h.cursor.outputPointer,
    done.input.trans h.cursor.inputPointer,done.table.trans h.cursor.table,done.live.trans h.cursor.live⟩,
    h.context.advance run (fun p _ => keep p) (fun p _ => keep p),
    fun p m => (keep p).trans (h.saved p m),fun p a b => (keep p).trans (h.frame p a b)⟩,
    ?_,?_,h.valid,h.value⟩⟩
  · rw [done.pc,direction,h.cursor.pc,BitVec.add_assoc]
    cases matched c.cpu y <;> rfl
  · rw [done.memory]; exact h.point
  · rw [done.memory]; exact h.root

theorem paired_publish (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : SignedPoint base a.cpu s x y) (hb : SignedPoint base b.cpu t x y) :
    ∃ sa sb ev, ev.length = 30 ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Published base a.cpu sa x y (orientOffset (matched a.cpu y)) ∧
      Published base b.cpu sb x y (orientOffset (matched b.cpu y)) := by
  obtain ⟨_,pa,xa,da⟩ := publish a ha
  obtain ⟨_,pb,xb,db⟩ := publish b hb
  obtain ⟨_,qa,ra⟩ := compare_point a xa da
  obtain ⟨_,qb,rb⟩ := compare_point b xb db
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have eq : matched a.cpu y = matched b.cpu y := by rw [matched,matched,same.field]
  rw [← work,← same.outputAddress] at pb
  rw [← work,← eq] at qb
  exact ⟨_,_,_,rfl,pa.append qa,pb.append qb,ra,rb⟩

#print axioms preserve_sign
#print axioms publish
#print axioms compare_point
#print axioms paired_publish

end Crypto.BlsSimpleSwu.ARM64
