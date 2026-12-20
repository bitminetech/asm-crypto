import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowBody
import Proofs.KzgVerifyBlobKzgProofBatch.ValidationInput

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

structure Context where
  image : Challenge.ARM64.Image
  profile : Placement
  base : Address
  stack : Address

abbrev Events := List (Crypto.ARM64.Imported.InstructionObservation)

inductive Trace where
  | stop (guard : Events)
  | fail (guard : Events) (row : RowTrace) (exit : Events)
  | more (guard : Events) (row : RowTrace) (gate jump : Events) (tail : Trace)

def guardLog (s : State) : Events := Crypto.HMACSHA256.ARM64.decodedEvents (test .validate) s
def jumpLog (s : State) : Events := Crypto.HMACSHA256.ARM64.decodedEvents (back .validate) s

structure Turn (ctx : Context) (v : Input) (w : Buffers) (i : Nat) (s : State)
    (trace : RowTrace) (u : State) (check : Check) : Prop where
  valid : w.Valid v
  lt : i < v.blobs.size
  guard : Guard .validate ctx.profile ctx.base i v.blobs.size s
  body : Body ctx.image (w.layout v i) w.proofs ctx.profile ctx.base ctx.stack v.blobs[i]
    (valid.key lt) (valid.proof lt) (testState s) trace u check

inductive Run (ctx : Context) (v : Input) (w : Buffers) :
    Nat → State → Trace → State → Option Check → Prop where
  | stop {i s} (done : v.blobs.size ≤ i)
      (guard : Guard .validate ctx.profile ctx.base i v.blobs.size s) :
      Run ctx v w i s (.stop (guardLog s)) (testState s) none
  | fail {i s trace u check} (turn : Turn ctx v w i s trace u check)
      (bad : u.readReg64 .x0 ≠ 0) (exit : Exit check ctx.profile ctx.base u) :
      Run ctx v w i s (.fail (guardLog s) trace (Reject.log check u)) (out check u) (some check)
  | more {i s trace u tail t k} (turn : Turn ctx v w i s trace u .proof)
      (ok : u.readReg64 .x0 = 0) (gate : Gate .proof ctx.profile ctx.base u)
      (jump : Back .validate ctx.profile ctx.base i v.blobs.size (next .proof ctx.base u))
      (rest : Run ctx v w (i+1) (backState (next .proof ctx.base u)) tail t k) :
      Run ctx v w i s (.more (guardLog s) trace (Reject.passLog .proof ctx.base u)
        (jumpLog (next .proof ctx.base u)) tail) t k

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : State}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}

theorem Turn.current (h : Turn ctx v w i s row u check) (pre : Rows v w.scratch s.mem i a) :
    Rows v w.scratch (testState s).mem i a :=
  (h.guard.current pre (h.valid.blob h.lt) rfl rfl).rows

theorem Turn.failure (h : Turn ctx v w i s row u check) (pre : Rows v w.scratch s.mem i a)
    (bad : u.readReg64 .x0 ≠ 0) :
    Failed v i a check ∧ u.readReg64 .x0 = check.raw := by
  have visited := h.body.checked.2.2
  rw [branch,if_neg bad] at visited
  exact ⟨h.valid.failed h.lt (h.current pre) visited,h.body.status (h.valid.blob h.lt) bad⟩

theorem Turn.advance (h : Turn ctx v w i s row u .proof) (pre : Rows v w.scratch s.mem i a)
    (ok : u.readReg64 .x0 = 0) (gate : Gate .proof ctx.profile ctx.base u)
    (jump : Back .validate ctx.profile ctx.base i v.blobs.size (next .proof ctx.base u)) :
    ∃ b, Rows v w.scratch (backState (next .proof ctx.base u)).mem (i+1) b := by
  have visited := h.body.checked.2.2
  rw [branch,if_pos ok] at visited
  obtain ⟨b,after⟩ := h.valid.step h.lt (h.current pre) visited
  have passed : Rows v w.scratch (next .proof ctx.base u).mem (i+1) b := by
    rw [(gate.run ok).2.2]
    exact after
  exact ⟨b,(jump.rows passed h.valid.ready).2.2⟩

def Result (ctx : Context) (v : Input) (w : Buffers) (t : State) : Option Check → Prop
  | some err => t.readReg64 .x0 = err.code ∧ reference v = (err.code,none)
  | none => t.pc = ctx.base + BitVec.ofNat 64 (armSite .validate).stop ∧
    ∃ a, Rows v w.scratch t.mem v.blobs.size a ∧
      Aligned v.blobs.size a ∧ reference v = (0,some (verdict v.setup a))

theorem Run.result (h : Run ctx v w i s trace t k) (pre : Rows v w.scratch s.mem i a) :
    Result ctx v w t k := by
  induction h generalizing a with
  | stop done guard =>
    obtain ⟨pc,rows,aligned,ref⟩ := guard.exit pre done
    exact ⟨pc,_,rows,aligned,ref⟩
  | @fail i s trace u check turn bad exit =>
    obtain ⟨failure,raw⟩ := turn.failure pre bad
    have run := Reject.rejected_placed failure exit.profile ctx.base u exit.pc exit.code exit.live raw exit.stack.1 exit.stack.2
    exact ⟨congrArg Prod.fst (run.2.1.symm.trans failure.answer),failure.answer⟩
  | more turn ok gate jump rest ih =>
    obtain ⟨_,nextRow⟩ := turn.advance pre ok gate jump
    exact ih nextRow

theorem Run.from_start (valid : w.Valid v) (h : Run ctx v w 0 s trace t k) : Result ctx v w t k :=
  h.result valid.start

#print axioms Turn.current
#print axioms Turn.failure
#print axioms Turn.advance
#print axioms Run.result
#print axioms Run.from_start
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
