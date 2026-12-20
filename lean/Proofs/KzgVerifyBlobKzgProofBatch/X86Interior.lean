import Proofs.KzgVerifyBlobKzgProofBatch.X86Pipeline
import Proofs.KzgVerifyBlobKzgProofBatch.X86SuccessReturn

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Interior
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
  | rejected (body : Pipeline.Trace)
  | checked (body : Pipeline.Trace) (ret : Records.Events)

def Trace.steps : Trace → Nat
  | .rejected tr => tr.steps
  | .checked tr e => tr.steps + e.length

structure Support (parent : BorrowScope) (ctx : Context) (rom : Rom) (v : Input)
    (w : Buffers) (cfg out : Address) (time : Nat) (s : Cpu) where
  body : Pipeline.Support parent ctx rom v w cfg out time s
  exit : ∀ {l u}, Pipeline.Run parent ctx rom v w cfg out time s l u none →
    Success.Start (records ctx parent) u

inductive Run (parent : BorrowScope) (ctx : Context) (rom : Rom) (v : Input)
    (w : Buffers) (cfg out : Address) (time : Nat) (s : Cpu) : Trace → Cpu → Prop where
  | rejected {l u err} (run : Pipeline.Run parent ctx rom v w cfg out time s l u (some err)) :
    Run parent ctx rom v w cfg out time s (.rejected l) u
  | checked {l u} (run : Pipeline.Run parent ctx rom v w cfg out time s l u none)
      (exit : Success.Start (records ctx parent) u) :
    Run parent ctx rom v w cfg out time s (.checked l (Success.log u)) (Success.cpu u)

variable {parent : BorrowScope} {ctx : Context} {rom : Rom} {v : Input} {w : Buffers}
    {cfg out : Address} {time : Nat} {s t u z : Cpu} {tr : Trace}

def Answer (v : Input) (out : Address) (u : Cpu) :=
  u.regs.get .rax = (reference v).1 ∧
  ∀ b, (reference v).2 = some b → (byteView u.mem).read64 out = if b then 1 else 0

theorem Support.answer (h : Support parent ctx rom v w cfg out time s)
    (run : Run parent ctx rom v w cfg out time s tr u) : Answer v out u := by
  cases run with
  | rejected bad =>
    obtain ⟨code,ref⟩ := bad.rejection
    unfold Answer
    rw [ref]
    exact ⟨code,by simp⟩
  | checked ok exit =>
    obtain ⟨_,_,b,ref,written⟩ := h.body.success ok
    have ret := exit.result
    unfold Answer
    rw [ref,ret.mem]
    refine ⟨ret.status,?_⟩
    intro x eq
    cases Option.some.inj eq
    exact written

theorem Support.pair (h : Support parent ctx rom v w cfg out time s)
    (g : Support parent ctx rom v w cfg out time t) :
    ∃ l u z, Run parent ctx rom v w cfg out time s l u ∧ Run parent ctx rom v w cfg out time t l z ∧
      Answer v out u ∧ Answer v out z := by
  obtain ⟨log,i,j,k,first,second⟩ := h.body.pair g.body
  suffices ∃ l u z, Run parent ctx rom v w cfg out time s l u ∧ Run parent ctx rom v w cfg out time t l z by
    obtain ⟨l,u,z,p,q⟩ := this
    exact ⟨l,u,z,p,q,h.answer p,g.answer q⟩
  cases k with
  | some err => exact ⟨_,i,j,.rejected first,.rejected second⟩
  | none =>
    have stack := (h.body.success first).2.1.trans (g.body.success second).2.1.symm
    have eq := (h.exit first).trace (g.exit second) stack
    refine ⟨_,_,Success.cpu j,.checked first (h.exit first),?_⟩
    rw [eq]
    exact .checked second (g.exit second)

#print axioms Support.answer
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Interior
