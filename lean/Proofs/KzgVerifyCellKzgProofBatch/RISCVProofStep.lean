import Proofs.KzgVerifyCellKzgProofBatch.RISCVProofGate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Proofs
open Entrance.Blocks (Context Installed Path)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof validateKzgG1Point)
open ProofRows (Checked row)
open Validate (Start Segment target launch after)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.KzgValidateG1.RISCV64 (instructionBound scopeAt Event)
open Crypto.BlsMillerLoop (Stack)
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.RISCV64.SailPort

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {y : KZGProof}

abbrev Trace := RowTrace (List Access) Event
abbrev Log := ValidationLog (List Access) Event

def allowance (_c : Context) := instructionBound + 16

inductive Step (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : CPU) : Trace → Option KZGProof → CPU → Prop where
  | more {env m test args body f tail u y}
      (visit : Visit c l v t p ys ps s env m test args body f u)
      (pass : Passage c .proofs (after (row l v ps.length) c (tested .proofs s) u))
      (run : Path c (after (row l v ps.length) c (tested .proofs s) u) tail (following .proofs (after (row l v ps.length) c (tested .proofs s) u)))
      (next : Here c l v t p ys (ps ++ [y]) (following .proofs (after (row l v ps.length) c (tested .proofs s) u))) :
      Step c l v t p ys ps s ⟨test,args,body,tail⟩ (some y) (following .proofs (after (row l v ps.length) c (tested .proofs s) u))
  | bad {env m test args body f tail u} (visit : Visit c l v t p ys ps s env m test args body f u)
      (fail : Reject c true (after (row l v ps.length) c (tested .proofs s) u))
      (run : Path c (after (row l v ps.length) c (tested .proofs s) u) tail (rejected true (after (row l v ps.length) c (tested .proofs s) u))) (err : reference v = (14,none)) :
      Step c l v t p ys ps s ⟨test,args,body,tail⟩ none (rejected true (after (row l v ps.length) c (tested .proofs s) u))

def traversal (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix) (ys : List CosetEvals) :
    ValidationLoop CPU (List Access) Event KZGProof where
  here := Here c l v t p ys
  step := Step c l v t p ys
  exitPath s log u := Path c s log u ∧ u = tested .proofs s

theorem Step.next {r : Trace} (h : Step c l v t p ys ps s r (some y) u) :
    Here c l v t p ys (ps ++ [y]) u ∧ Entrance.Arrays.Keep s u := by
  cases h with
  | more visit pass _ start => exact ⟨start,visit.keep.trans pass.keep⟩

theorem Visit.cost {env m test args body f} (h : Visit c l v t p ys ps s env m test args body f u) (tail : List (List Access))
    (len : tail.length ≤ 4) : (RowTrace.mk test args body tail).length ≤ allowance c := by
  have count : args.length = 8 := h.segment.count
  have bound := h.segment.bounded
  simp only [RowTrace.length,allowance,h.length,count]
  omega

theorem Visit.step {q : CPU} {env m test args body f envT n j}
    (h : Visit c l v t p ys ps s env m test args body f u)
    (g : Visit c l v w p ys ps z envT n test args body j q)
    (a : Post c t (after (row l v ps.length) c (tested .proofs s) u)) (b : Post c w (after (row l v ps.length) c (tested .proofs z) q)) :
    ∃ r signal out last, RowTrace.length r ≤ allowance c ∧
      Step c l v t p ys ps s r signal out ∧ Step c l v w p ys ps z r signal last := by
  rcases h.decidePair g a b with ⟨y,first,second,l,r⟩ | ⟨first,second,err⟩
  · obtain ⟨tail,one,two,n⟩ := first.paired second
    exact ⟨_,some y,_,_,h.cost tail (by omega),.more h first one l,.more g second two r⟩
  · obtain ⟨tail,one,two,n⟩ := first.paired second
    exact ⟨_,none,_,_,h.cost tail (by omega),.bad h first one err,.bad g second two err⟩

#print axioms Step.next
#print axioms Visit.cost
#print axioms Visit.step
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Proofs
