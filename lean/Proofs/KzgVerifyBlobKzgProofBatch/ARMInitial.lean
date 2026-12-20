import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationExit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomStage

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initial
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Validation (Context)
open Transcript (Randomized)

def records (ctx : Context) (parent : BorrowScope) : Records.Context :=
  ⟨ctx.profile,ctx.base,parent⟩

inductive Trace where
  | rejected (validation : Validation.Trace)
  | accepted (validation : Validation.Trace) (challenge : RandomStage.Trace)

def Trace.steps : Trace → Nat
  | .rejected l => l.steps
  | .accepted l k => l.steps + k.steps

structure Support (parent : BorrowScope) (link : Address) (ctx : Context) (v : Input) (w : Buffers)
    (time : Nat) (s : State) where
  extent : 24 + 131072*v.blobs.size < 2^64
  validate : Validation.Support link ctx v w s
  transcript : ∀ {l u a}, Validation.Run ctx v w 0 s l u none →
    Rows v w.scratch u.mem v.blobs.size a →
    RandomStage.Support (records ctx parent) w v a (time + l.steps) u

inductive Run (parent : BorrowScope) (ctx : Context) (v : Input) (w : Buffers) (time : Nat)
    (s : State) : Trace → State → Option Check → Prop where
  | rejected {l u err} (checked : Validation.Run ctx v w 0 s l u (some err))
      (answer : Validation.Result ctx v w u (some err)) :
    Run parent ctx v w time s (.rejected l) u (some err)
  | accepted {l i a k u} (checked : Validation.Run ctx v w 0 s l i none)
      (rows : Rows v w.scratch i.mem v.blobs.size a)
      (ref : reference v = (0,some (verdict v.setup a)))
      (challenge : RandomStage.Run (records ctx parent) w v a (time + l.steps) i k u) :
    Run parent ctx v w time s (.accepted l k) u none

variable {parent : BorrowScope} {link : Address} {ctx : Context} {v : Input} {w : Buffers} {time : Nat}
  {s t u z : State} {l : Trace} {err : Check}

theorem Run.rejection (h : Run parent ctx v w time s l u (some err)) :
    u.readReg64 .x0 = err.code ∧ reference v = (err.code,none) := by
  cases h with
  | rejected _ answer => exact answer

theorem Run.success (h : Run parent ctx v w time s l u none) :
    u.pc = ctx.base + 584#64 ∧
      ∃ a, Randomized v w.scratch u.mem a ∧ reference v = (0,some (verdict v.setup a)) := by
  cases h with
  | accepted _ _ ref challenge => exact ⟨challenge.result.1,_,challenge.result.2.2,ref⟩

theorem Support.pair (h : Support parent link ctx v w time s)
    (g : Support parent link ctx v w time t) :
    ∃ l u z k, Run parent ctx v w time s l u k ∧ Run parent ctx v w time t l z k := by
  obtain ⟨log,i,j,k,first,second,left,right⟩ := h.validate.pair g.validate
  cases k with
  | some err => exact ⟨_,i,j,_,.rejected first left,.rejected second right⟩
  | none =>
    obtain ⟨_,a,rows,_,ref⟩ := left
    obtain ⟨_,b,other,_,_⟩ := right
    have eq : a = b := by
      have same := rows.done.symm.trans other.done
      cases same
      rfl
    subst b
    have stack := h.validate.same_stack g.validate first second
    obtain ⟨trace,u,z,one,two⟩ := (h.transcript first rows).pair (g.transcript second other)
      stack h.extent rows other
    exact ⟨_,u,z,none,.accepted first rows ref one,.accepted second other ref two⟩

#print axioms Run.rejection
#print axioms Run.success
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initial
