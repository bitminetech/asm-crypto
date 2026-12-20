import Proofs.KzgVerifyBlobKzgProofBatch.X86Interior
import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeFront

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Journey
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


open Initialize (Front Route first)
open Interior (Answer)
attribute [local irreducible] first

inductive Trace where
  | early (enter : Records.Events)
  | full (enter : Records.Events) (body : Interior.Trace)

def Trace.steps : Trace → Nat
  | .early e => e.length
  | .full e l => e.length + l.steps

structure Support (parent : BorrowScope) (ctx : Context) (rom : Rom) (v : Input)
    (w : Buffers) (cfg out : Address) (time : Nat) (s : Cpu) where
  front : Front (records ctx parent) v s
  body : ∀ {e}, Route (records ctx parent) v s e →
    Interior.Support parent ctx rom v w cfg out (time + e.length) (first s)

inductive Run (parent : BorrowScope) (ctx : Context) (rom : Rom) (v : Input)
    (w : Buffers) (cfg out : Address) (time : Nat) (s : Cpu) : Trace → Cpu → Prop where
  | early {e u} (path : Entrance.Run (records ctx parent) v s e u false) :
      Run parent ctx rom v w cfg out time s (.early e) u
  | full {e l u} (path : Route (records ctx parent) v s e)
      (rest : Interior.Run parent ctx rom v w cfg out (time + e.length) (first s) l u) :
      Run parent ctx rom v w cfg out time s (.full e l) u

variable {parent : BorrowScope} {ctx : Context} {rom : Rom} {v : Input} {w : Buffers}
    {cfg out : Address} {time : Nat} {s t u z : Cpu} {tr : Trace}

theorem Support.answer (h : Support parent ctx rom v w cfg out time s) (r : Run parent ctx rom v w cfg out time s tr u) :
    Answer v out u := by
  cases r with
  | early path =>
    cases path.result with
    | rejected ref restore => exact ⟨ref.1,fun _ eq => by rw [ref.2] at eq; cases eq⟩
  | full path rest => exact (h.body path).answer rest

theorem Support.pair (h : Support parent ctx rom v w cfg out time s) (g : Support parent ctx rom v w cfg out time t)
    (same : Entrance.Same s t) :
    ∃ l u z, Run parent ctx rom v w cfg out time s l u ∧ Run parent ctx rom v w cfg out time t l z ∧
      Answer v out u ∧ Answer v out z := by
  rcases h.front.pair g.front same with ⟨e,i,j,left,right⟩ | ⟨_,e,left,right⟩
  · exact ⟨_,i,j,.early left,.early right,h.answer (.early left),g.answer (.early right)⟩
  · obtain ⟨l,i,j,a,b,p,q⟩ := (h.body left).pair (g.body right)
    exact ⟨_,i,j,.full left a,.full right b,p,q⟩

#print axioms Support.answer
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Journey
