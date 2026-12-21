import Proofs.KzgVerifyCellKzgProofBatch.X86CellGate
import Proofs.KzgVerifyCellKzgProofBatch.ValidationLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Cells
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked)
open Parse (child target Start ParserGrant)
open Crypto.Kzg.BlobToPoly.X86_64 (CellVerifierSite SerialResult)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {y : CosetEvals}

abbrev Trace := RowTrace Event Event
abbrev Log := ValidationLog Event Event

def allowance := 512 * 64 + 22 + 16

inductive Step (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (ys : List CosetEvals) (s : Cpu) : Trace → Option CosetEvals → Cpu → Prop where
  | more {test args body tail u y}
      (visit : Visit c l v t p ys s test args body u)
      (pass : Passage c .cells u)
      (run : Path c u tail (following .cells u))
      (next : Here c l v t p (ys ++ [y]) (following .cells u)) :
      Step c l v t p ys s ⟨test,args,body,tail⟩ (some y) (following .cells u)
  | bad {test args body tail u} (visit : Visit c l v t p ys s test args body u)
      (fail : Return c .cells false u)
      (run : Path c u tail (gated .cells u)) (err : reference v = (10,none)) :
      Step c l v t p ys s ⟨test,args,body,tail⟩ none (gated .cells u)

def traversal (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix) :
    ValidationLoop Cpu Event Event CosetEvals where
  here := Here c l v t p
  step := Step c l v t p
  exitPath s log u := Path c s log u ∧ u = tested .cells s

variable {test args body : List Event} {r : Trace}

theorem Step.next (h : Step c l v t p ys s r (some y) u) :
    Here c l v t p (ys ++ [y]) u ∧ Entrance.Arrays.Keep s u := by
  cases h with
  | more visit pass _ start => exact ⟨start,visit.keep.trans pass.keep⟩

theorem Visit.cost (h : Visit c l v t p ys s test args body u) (tail : List Event)
    (len : tail.length ≤ 4) : (RowTrace.mk test args body tail).length ≤ allowance := by
  have count : args.length = 6 := h.count
  have bound := h.bound
  simp only [RowTrace.length,allowance,h.length,count]
  omega

theorem Visit.step {q : Cpu} (h : Visit c l v t p ys s test args body u)
    (g : Visit c l v w p ys z test args body q)
    (same : stack t = stack w) (a : Post c t u) (b : Post c w q) :
    ∃ r signal out last, RowTrace.length r ≤ allowance ∧
      Step c l v t p ys s r signal out ∧ Step c l v w p ys z r signal last := by
  have sp := h.state.bind.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.state.bind.sp.symm)
  rcases h.decidePair g a b with ⟨y,first,second,l,r⟩ | ⟨first,second,err⟩
  · obtain ⟨tail,one,two,n⟩ := first.paired second sp
    exact ⟨_,some y,_,_,h.cost tail (by omega),.more h first one l,.more g second two r⟩
  · obtain ⟨tail,one,two,n⟩ := first.paired second
    exact ⟨_,none,_,_,h.cost tail (by omega),.bad h first one err,.bad g second two err⟩

#print axioms Step.next
#print axioms Visit.cost
#print axioms Visit.step
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Cells
