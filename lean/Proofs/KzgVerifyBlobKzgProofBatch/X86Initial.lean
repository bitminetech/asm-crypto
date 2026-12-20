import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationExit
import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomStage

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initial
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Validation (Context)
open Transcript (Randomized)

def records (ctx : Context) (parent : BorrowScope) : Records.Context :=
  ⟨ctx.profile,ctx.base,parent,ctx.adx,ctx.auth⟩

inductive Trace where
  | rejected (validation : Validation.Trace)
  | accepted (validation : Validation.Trace) (challenge : RandomStage.Trace)

def Trace.steps : Trace → Nat
  | .rejected l => l.steps
  | .accepted l k => l.steps + k.steps

structure Support (parent : BorrowScope) (ctx : Context) (v : Input) (w : Buffers)
    (time : Nat) (s : Cpu) where
  extent : 24 + 131072*v.blobs.size < 2^64
  validate : Validation.Support ctx v w s
  transcript : ∀ {l u a}, Validation.Run ctx v w 0 s l u none →
    Rows v w.scratch (byteView u.mem) v.blobs.size a →
    RandomStage.Support (records ctx parent) w v a (time + l.steps) u

inductive Run (parent : BorrowScope) (ctx : Context) (v : Input) (w : Buffers) (time : Nat)
    (s : Cpu) : Trace → Cpu → Option Check → Prop where
  | rejected {l u err} (checked : Validation.Run ctx v w 0 s l u (some err))
      (answer : Validation.Result ctx v w u (some err)) :
    Run parent ctx v w time s (.rejected l) u (some err)
  | accepted {l i a k u} (checked : Validation.Run ctx v w 0 s l i none)
      (rows : Rows v w.scratch (byteView i.mem) v.blobs.size a)
      (ref : reference v = (0,some (verdict v.setup a)))
      (challenge : RandomStage.Run (records ctx parent) w v a (time + l.steps) i k u) :
    Run parent ctx v w time s (.accepted l k) u none

variable {parent : BorrowScope}  {ctx : Context} {v : Input} {w : Buffers} {time : Nat}
  {s t u z : Cpu} {l : Trace} {err : Check}

theorem Run.rejection (h : Run parent ctx v w time s l u (some err)) :
    u.regs.get .rax = err.code ∧ reference v = (err.code,none) := by
  cases h with
  | rejected _ answer => exact answer

theorem Run.success (h : Run parent ctx v w time s l u none) :
    u.rip = ctx.base + 704#64 ∧
      ∃ a, Randomized v w.scratch (byteView u.mem) a ∧ reference v = (0,some (verdict v.setup a)) := by
  cases h with
  | accepted _ _ ref challenge => exact ⟨challenge.result.1,_,challenge.result.2.2,ref⟩

theorem Support.pair (h : Support parent ctx v w time s)
    (g : Support parent ctx v w time t) :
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initial
