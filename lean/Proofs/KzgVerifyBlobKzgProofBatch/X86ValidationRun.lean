import Proofs.KzgVerifyBlobKzgProofBatch.X86RowBody
import Proofs.KzgVerifyBlobKzgProofBatch.ValidationInput

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

structure Context where
  image : Challenge.X86_64.Image
  profile : Placement
  base : Address
  stack : Address
  adx : Bool
  auth : Authority

abbrev Events := List (Crypto.X86_64.Event)

inductive Trace where
  | stop (guard : Events)
  | fail (guard : Events) (row : RowTrace) (exit : Events)
  | more (guard : Events) (row : RowTrace) (gate jump : Events) (tail : Trace)

def guardLog (s : Cpu) : Events := Crypto.Kzg.CellChallenge.X86_64.eventsFor (test .validate) s
def jumpLog (s : Cpu) : Events := Crypto.Kzg.CellChallenge.X86_64.eventsFor (back .validate) s

structure Turn (ctx : Context) (v : Input) (w : Buffers) (i : Nat) (s : Cpu)
    (trace : RowTrace) (u : Cpu) (check : Check) : Prop where
  valid : w.Valid v
  lt : i < v.blobs.size
  guard : Guard .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s
  body : Body ctx.image (w.layout v i) w.proofs ctx.profile ctx.base ctx.stack v.blobs[i]
    (valid.key lt) (valid.proof lt) ctx.adx ctx.auth (testState s) trace u check

inductive Run (ctx : Context) (v : Input) (w : Buffers) :
    Nat → Cpu → Trace → Cpu → Option Check → Prop where
  | stop {i s} (done : v.blobs.size ≤ i)
      (guard : Guard .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s) :
      Run ctx v w i s (.stop (guardLog s)) (testState s) none
  | fail {i s trace u check} (turn : Turn ctx v w i s trace u check)
      (bad : u.regs.get .rax ≠ 0) (exit : Exit check ctx.profile ctx.base ctx.adx ctx.auth u) :
      Run ctx v w i s (.fail (guardLog s) trace (Reject.log check u)) (out check u) (some check)
  | more {i s trace u tail t k} (turn : Turn ctx v w i s trace u .proof)
      (ok : u.regs.get .rax = 0) (gate : Gate .proof ctx.profile ctx.base ctx.adx ctx.auth u)
      (jump : Back .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth (next .proof ctx.base u))
      (valid : (⟨Loops.addr (next .proof ctx.base u),8⟩ : Region).Valid)
      (free : (⟨Loops.addr (next .proof ctx.base u),8⟩ : Region).Disjoint w.scratch)
      (rest : Run ctx v w (i+1) (backState (next .proof ctx.base u)) tail t k) :
      Run ctx v w i s (.more (guardLog s) trace (Reject.passLog .proof ctx.base u)
        (jumpLog (next .proof ctx.base u)) tail) t k

variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}

theorem Turn.current (h : Turn ctx v w i s row u check) (pre : Rows v w.scratch (Crypto.X86_64.byteView s.mem) i a) :
    Rows v w.scratch (Crypto.X86_64.byteView (testState s).mem) i a :=
  (h.guard.current pre (h.valid.blob h.lt) rfl rfl).rows

theorem Turn.failure (h : Turn ctx v w i s row u check) (pre : Rows v w.scratch (Crypto.X86_64.byteView s.mem) i a)
    (bad : u.regs.get .rax ≠ 0) :
    Failed v i a check ∧ u.regs.get .rax = check.raw := by
  have visited := h.body.checked.2.2
  rw [branch,if_neg bad] at visited
  exact ⟨h.valid.failed h.lt (h.current pre) visited,h.body.status (h.valid.blob h.lt) bad⟩

theorem Turn.advance (h : Turn ctx v w i s row u .proof) (pre : Rows v w.scratch (Crypto.X86_64.byteView s.mem) i a)
    (ok : u.regs.get .rax = 0) (gate : Gate .proof ctx.profile ctx.base ctx.adx ctx.auth u)
    (jump : Back .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth (next .proof ctx.base u))
    (valid : (⟨Loops.addr (next .proof ctx.base u),8⟩ : Region).Valid)
      (free : (⟨Loops.addr (next .proof ctx.base u),8⟩ : Region).Disjoint w.scratch) :
    ∃ b, Rows v w.scratch (Crypto.X86_64.byteView (backState (next .proof ctx.base u)).mem) (i+1) b := by
  have visited := h.body.checked.2.2
  rw [branch,if_pos ok] at visited
  obtain ⟨b,after⟩ := h.valid.step h.lt (h.current pre) visited
  have passed : Rows v w.scratch (Crypto.X86_64.byteView (next .proof ctx.base u).mem) (i+1) b := by
    rw [(gate.run ok).2.2]
    exact after
  exact ⟨b,(jump.rows passed h.valid.ready valid free).2.2⟩

def Result (ctx : Context) (v : Input) (w : Buffers) (t : Cpu) : Option Check → Prop
  | some err => t.regs.get .rax = err.code ∧ reference v = (err.code,none)
  | none => t.rip = ctx.base + BitVec.ofNat 64 (x86Site .validate).stop ∧
    ∃ a, Rows v w.scratch (Crypto.X86_64.byteView t.mem) v.blobs.size a ∧
      Aligned v.blobs.size a ∧ reference v = (0,some (verdict v.setup a))

theorem Run.result (h : Run ctx v w i s trace t k) (pre : Rows v w.scratch (Crypto.X86_64.byteView s.mem) i a) :
    Result ctx v w t k := by
  induction h generalizing a with
  | stop done guard =>
    obtain ⟨pc,rows,aligned,ref⟩ := guard.exit pre done
    exact ⟨pc,_,rows,aligned,ref⟩
  | @fail i s trace u check turn bad exit =>
    obtain ⟨failure,raw⟩ := turn.failure pre bad
    have run := Reject.rejected_placed failure ctx.adx exit.profile ctx.base ctx.auth u exit.pc exit.image exit.entry exit.live raw exit.grants exit.target exit.ret
    exact ⟨congrArg Prod.fst (run.2.1.symm.trans failure.answer),failure.answer⟩
  | more turn ok gate jump valid free rest ih =>
    obtain ⟨_,nextRow⟩ := turn.advance pre ok gate jump valid free
    exact ih nextRow

theorem Run.from_start (valid : w.Valid v) (h : Run ctx v w 0 s trace t k) : Result ctx v w t k :=
  h.result valid.start

#print axioms Turn.current
#print axioms Turn.failure
#print axioms Turn.advance
#print axioms Run.result
#print axioms Run.from_start
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
