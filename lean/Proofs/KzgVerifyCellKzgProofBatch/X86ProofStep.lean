import Proofs.KzgVerifyCellKzgProofBatch.X86ProofGate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Proofs
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof validateKzgG1Point)
open ProofRows (Checked row)
open Validate (Start Segment target launch)
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open Crypto.KzgValidateG1.X86_64 (instructionBound)
open Crypto.BlsMillerLoop (Stack)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {y : KZGProof}

abbrev Trace := RowTrace Event Event
abbrev Log := ValidationLog Event Event

def allowance (c : Context) := instructionBound c.adx + 16

inductive Step (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : Cpu) : Trace → Option KZGProof → Cpu → Prop where
  | more {test args body tail u y}
      (visit : Visit c l v t p ys ps s test args body u)
      (pass : Passage c .proofs u)
      (run : Path c u tail (following .proofs u))
      (next : Here c l v t p ys (ps ++ [y]) (following .proofs u)) :
      Step c l v t p ys ps s ⟨test,args,body,tail⟩ (some y) (following .proofs u)
  | bad {test args body tail u} (visit : Visit c l v t p ys ps s test args body u)
      (fail : Reject c true u)
      (run : Path c u tail (rejected true u)) (err : reference v = (14,none)) :
      Step c l v t p ys ps s ⟨test,args,body,tail⟩ none (rejected true u)

def traversal (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix) (ys : List CosetEvals) :
    ValidationLoop Cpu Event Event KZGProof where
  here := Here c l v t p ys
  step := Step c l v t p ys
  exitPath s log u := Path c s log u ∧ u = tested .proofs s

theorem Step.next {r : Trace} (h : Step c l v t p ys ps s r (some y) u) :
    Here c l v t p ys (ps ++ [y]) u ∧ Entrance.Arrays.Keep s u := by
  cases h with
  | more visit pass _ start => exact ⟨start,visit.keep.trans pass.keep⟩

theorem Visit.cost {test args body} (h : Visit c l v t p ys ps s test args body u) (tail : List Event)
    (len : tail.length ≤ 4) : (RowTrace.mk test args body tail).length ≤ allowance c := by
  have count : args.length = 5 := h.segment.count
  have bound := h.segment.bounded
  simp only [RowTrace.length,allowance,h.length,count]
  omega

theorem Visit.step {q : Cpu} {test args body}
    (h : Visit c l v t p ys ps s test args body u)
    (g : Visit c l v w p ys ps z test args body q)
    (same : stack t = stack w) (a : Post c t u) (b : Post c w q) :
    ∃ r signal out last, RowTrace.length r ≤ allowance c ∧
      Step c l v t p ys ps s r signal out ∧ Step c l v w p ys ps z r signal last := by
  have sp := h.state.bind.sp.trans ((congrArg Stack.body same).trans g.state.bind.sp.symm)
  rcases h.decidePair g a b with ⟨y,first,second,l,r⟩ | ⟨first,second,err⟩
  · obtain ⟨tail,one,two,n⟩ := first.paired second sp
    exact ⟨_,some y,_,_,h.cost tail (by omega),.more h first one l,.more g second two r⟩
  · obtain ⟨tail,one,two,n⟩ := first.paired second
    exact ⟨_,none,_,_,h.cost tail (by omega),.bad h first one err,.bad g second two err⟩

#print axioms Step.next
#print axioms Visit.cost
#print axioms Visit.step
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Proofs
