import Proofs.KzgRecoverCellsAndKzgProofs.Duplicate
import Proofs.KzgRecoverCellsAndKzgProofs.Widths
import Proofs.KzgExtendedCells.Reference
import Proofs.KzgCosetFft.Reference

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Transforms
open Arena (Area area VectorAt Roots)
open Pipeline (Block)
open EthLib.Cryptography.Kzg (CosetEvals fftField cosetFftField)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.Fft (Request encoded read_encoded decoded)
open Crypto.Kzg.ExtendedCells (table table_rep encoded_rep)

inductive Step where
  | forward | numerator | shift | denominator | restore

def Step.inv : Step → Bool
  | .numerator | .restore => true
  | _ => false

def Step.coset : Step → Bool
  | .forward | .numerator => false
  | _ => true

def Step.buffer : Step → Area
  | .forward | .denominator => .values
  | _ => .extended

def input (v : Input) (ys : Array CosetEvals) : Step → Block
  | .forward | .denominator => Short.coeffBlock v
  | .numerator => ⟨Pipeline.times v ys,Pipeline.timesSize v ys⟩
  | .shift => ⟨Pipeline.numerator v ys,Pipeline.numeratorSize v ys⟩
  | .restore => ⟨Pipeline.quotient v ys,Pipeline.quotientSize v ys⟩

def output (v : Input) (ys : Array CosetEvals) : Step → Block
  | .forward => ⟨Pipeline.zeroEval v,Pipeline.evalSize v⟩
  | .numerator => ⟨Pipeline.numerator v ys,Pipeline.numeratorSize v ys⟩
  | .shift => ⟨Pipeline.shifted v ys,Pipeline.shiftedSize v ys⟩
  | .denominator => ⟨Pipeline.denominator v,Pipeline.denominatorSize v⟩
  | .restore => ⟨Pipeline.restored v ys,Pipeline.restoredSize v ys⟩

def result (b : Step) (x : Block) :=
  if b.coset then cosetFftField x.toArray Pipeline.roots b.inv
  else fftField x.toArray Pipeline.roots b.inv

theorem computed (v : Input) (ys : Array CosetEvals) (b : Step) :
    (output v ys b).toArray = result b (input v ys b) := by
  cases b <;> simp only [result,output,input,Step.coset,Step.inv,Bool.false_eq_true,if_false,if_true,
    Short.coeffBlock_eq] <;> rfl

def answer (b : Step) (r : Request) (m : Arm64.Memory) :=
  if b.coset then CosetFft.answer r m else r.answer m

variable {l : Layout} {v : Input} {ys : Array CosetEvals} {m n : Arm64.Memory} {b : Step}
  {r : Request}

structure Matches (b : Step) (l : Layout) (v : Input) (r : Request) : Prop where
  values : r.state = area l v b.buffer
  table : r.roots = area l v .roots
  size : r.n = 8192
  direction : r.inverse = b.inv

theorem Matches.answer_eq (h : Matches b l v r)
    (data : VectorAt l v b.buffer m (input v ys b)) (roots : Roots l v m) :
    answer b r m = encoded (output v ys b) := by
  have values : words (area l v b.buffer) m 0 8192 = encoded (input v ys b) := read_encoded data
  have tableEq := read_encoded (table_rep (a := area l v .roots) roots)
  have same : ExtendedCells.table.toArray = Pipeline.roots := rfl
  unfold answer
  rw [CosetFft.answer,Request.answer,h.size,h.values,h.table,h.direction,values,tableEq]
  simp only [CosetFft.reference,Fft.reference,decoded,same]
  rw [encoded,computed,result]
  split <;> rfl

theorem Matches.transform (h : Matches b l v r)
    (data : VectorAt l v b.buffer m (input v ys b)) (roots : Roots l v m)
    (out : words r.state n 0 r.n = answer b r m) :
    VectorAt l v b.buffer n (output v ys b) := by
  rw [h.size,h.values,h.answer_eq data roots] at out
  exact encoded_rep _ out

#print axioms computed
#print axioms Matches.answer_eq
#print axioms Matches.transform
end Crypto.Kzg.RecoverCellsAndKzgProofs.Transforms
