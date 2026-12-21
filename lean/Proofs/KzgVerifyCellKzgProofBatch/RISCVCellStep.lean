import Proofs.KzgVerifyCellKzgProofBatch.RISCVCellGate
import Proofs.KzgVerifyCellKzgProofBatch.ValidationLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Cells
open Entrance.Blocks (Context Installed Path)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.RISCV64 (CellVerifierSite SerialResult)
open Crypto.RISCV64 (Access)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Prefix}
  {ys : List CosetEvals} {y : CosetEvals}

abbrev Trace := RowTrace (List Access) (List Access)
abbrev Log := ValidationLog (List Access) (List Access)

def allowance := 2048 * 64 + 36 + 16

inductive Step (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix)
    (ys : List CosetEvals) (s : CPU) : Trace → Option CosetEvals → CPU → Prop where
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

def traversal (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix) :
    ValidationLoop CPU (List Access) (List Access) CosetEvals where
  here := Here c l v t p
  step := Step c l v t p
  exitPath s log u := Path c s log u ∧ u = tested .cells s

variable {test args body : List (List Access)} {r : Trace}

theorem Step.next (h : Step c l v t p ys s r (some y) u) :
    Here c l v t p (ys ++ [y]) u ∧ Entrance.Arrays.Keep s u := by
  cases h with
  | more visit pass _ start => exact ⟨start,visit.keep.trans pass.keep⟩

theorem Visit.cost (h : Visit c l v t p ys s test args body u) (tail : List (List Access))
    (len : tail.length ≤ 4) : (RowTrace.mk test args body tail).length ≤ allowance := by
  have count : args.length = 7 := h.count
  have bound := h.bound
  simp only [RowTrace.length,allowance,h.length,count]
  omega

theorem Visit.step {q : CPU} (h : Visit c l v t p ys s test args body u)
    (g : Visit c l v w p ys z test args body q)
    (a : Post c t u) (b : Post c w q) :
    ∃ r signal out last, RowTrace.length r ≤ allowance ∧
      Step c l v t p ys s r signal out ∧ Step c l v w p ys z r signal last := by
  rcases h.decidePair g a b with ⟨y,first,second,l,r⟩ | ⟨first,second,err⟩
  · obtain ⟨tail,one,two,n⟩ := first.paired second
    exact ⟨_,some y,_,_,h.cost tail (by omega),.more h first one l,.more g second two r⟩
  · obtain ⟨tail,one,two,n⟩ := first.paired second
    exact ⟨_,none,_,_,h.cost tail (by omega),.bad h first one err,.bad g second two err⟩

#print axioms Step.next
#print axioms Visit.cost
#print axioms Visit.step
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Cells
