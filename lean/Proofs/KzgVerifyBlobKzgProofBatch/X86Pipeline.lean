import Proofs.KzgVerifyBlobKzgProofBatch.X86Initial
import Proofs.KzgVerifyBlobKzgProofBatch.X86Decision

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Pipeline
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Validation (Context)
open Initial (records)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Transcript (Randomized)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

inductive Trace where
  | rejected (init : Initial.Trace)
  | checked (init : Initial.Trace) (decision : Decision.Trace)

def Trace.steps : Trace → Nat
  | .rejected tr => tr.steps
  | .checked tr d => tr.steps + d.steps

structure Support (parent : BorrowScope) (ctx : Context) (rom : Rom) (v : Input)
    (w : Buffers) (cfg out : Address) (time : Nat) (s : Cpu) where
  first : Initial.Support parent ctx v w time s
  last : ∀ {l i a}, Initial.Run parent ctx v w time s l i none →
    Randomized v w.scratch (byteView i.mem) a →
    Decision.Support (records ctx parent) rom v w.scratch cfg out a i

inductive Run (parent : BorrowScope) (ctx : Context) (rom : Rom) (v : Input)
    (w : Buffers) (cfg out : Address) (time : Nat) (s : Cpu) :
    Trace → Cpu → Option Check → Prop where
  | rejected {l u err} (init : Initial.Run parent ctx v w time s l u (some err)) :
    Run parent ctx rom v w cfg out time s (.rejected l) u (some err)
  | checked {l i a k u} (init : Initial.Run parent ctx v w time s l i none)
      (rows : Randomized v w.scratch (byteView i.mem) a)
      (decision : Decision.Run (records ctx parent) rom v w.scratch cfg out a i k u) :
    Run parent ctx rom v w cfg out time s (.checked l k) u none

variable {parent : BorrowScope} {ctx : Context} {rom : Rom} {v : Input} {w : Buffers}
    {cfg out : Address} {time : Nat} {s t u z : Cpu} {tr : Trace} {err : Check}

theorem Support.after_init (h : Support parent ctx rom v w cfg out time s)
    {l : Initial.Trace} (init : Initial.Run parent ctx v w time s l u none) :
    PointArgs.sp u = ctx.stack + 8#64 := by
  cases init with
  | accepted checked rows ref challenge =>
    exact challenge.result.2.1.trans (h.first.validate.exit_stack .first checked rfl)

theorem Run.rejection (h : Run parent ctx rom v w cfg out time s tr u (some err)) :
    u.regs.get .rax = err.code ∧ reference v = (err.code,none) := by
  cases h with
  | rejected init => exact init.rejection

theorem Support.success (h : Support parent ctx rom v w cfg out time s)
    (run : Run parent ctx rom v w cfg out time s tr u none) :
    u.rip = ctx.base + 2268#64 ∧ PointArgs.sp u = ctx.stack + 8#64 ∧
    ∃ b, reference v = (0,some b) ∧ (byteView u.mem).read64 out = if b then 1 else 0 := by
  cases run with
  | checked init rows decision =>
    obtain ⟨pos,stack,_,answer⟩ := decision.result h.first.validate.valid.ready
    exact ⟨pos,by rw [stack,h.after_init init],answer⟩

theorem Support.pair (h : Support parent ctx rom v w cfg out time s)
    (g : Support parent ctx rom v w cfg out time t) :
    ∃ l u z k, Run parent ctx rom v w cfg out time s l u k ∧
      Run parent ctx rom v w cfg out time t l z k := by
  obtain ⟨log,i,j,k,first,second⟩ := h.first.pair g.first
  cases k with
  | some err => exact ⟨_,i,j,_,.rejected first,.rejected second⟩
  | none =>
    obtain ⟨_,a,rows,_⟩ := first.success
    obtain ⟨_,b,other,_⟩ := second.success
    have eq : a = b := by
      have same := rows.rows.done.symm.trans other.rows.done
      cases same
      rfl
    subst b
    have stack := (h.after_init first).trans (g.after_init second).symm
    obtain ⟨_,u,z,p,q⟩ := (h.last first rows).pair (g.last second other)
      h.first.validate.valid.ready stack rows other
    exact ⟨_,u,z,none,.checked first rows p,.checked second other q⟩

#print axioms Support.after_init
#print axioms Run.rejection
#print axioms Support.success
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Pipeline
