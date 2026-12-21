import Proofs.KzgVerifyCellKzgProofBatch.InterpolationState
import Proofs.KzgVerifyCellKzgProofBatch.InterpolationData
import Proofs.KzgVerifyCellKzgProofBatch.InterpolationResult

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator

open EthLib.Cryptography.Kzg (CosetEvals interpolateCosetEvals)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open FrInverse (encodeValue)
open BatchInverse (residue scalar_same words)
open CellRow (make)
open Table (Room)

structure Row (l : Layout) (v : Input) (a : Values) (es : Array CosetEvals)
    (i : Nat) (sum coeff : Array Fr) : Prop where
  batch : Batch a v es
  lt : i < v.commitments.size
  prefixOK : prefixSum a es i = .ok sum
  width : sum.size = 64
  interp : interpolateCosetEvals (a.shifts[i]'(lt.trans_eq batch.shifts.symm))
    (es[i]'(lt.trans_eq batch.cells.symm)) = .ok coeff
  len : coeff.size = 64

variable {l : Layout} {v : Input} {a : Values} {es : Array CosetEvals}
  {i : Nat} {m t : Arm64.Memory} {k : Stack} {sum coeff : Array Fr} {table inverse : Region}

def Row.power (r : Row l v a es i sum coeff) := a.powers[i]'(r.lt.trans_eq r.batch.powers.symm)

theorem Progress.prepare (h : Progress l v a es i m) (lt : i < v.commitments.size) :
    ∃ sum coeff, Row l v a es i sum coeff ∧ Stored l v sum m := by
  obtain ⟨sum,prior,width,values⟩ := h.result
  obtain ⟨coeff,interp,len⟩ := h.batch.interpolate lt
  exact ⟨sum,coeff,⟨h.batch,lt,prior,width,interp,len⟩,values⟩

attribute [local irreducible] words Interpolate.reference interpolateCosetEvals

theorem Row.result (r : Row l v a es i sum coeff) (h : Source l v a es i m)
    (call : Interpolate.Complete (make l v i).poly table (Shifts.cell l v i) inverse m t) :
    words (make l v i).poly t 0 64 = coeff.toList.map encodeValue := by
  have held := h.remaining i (r.lt.trans_eq r.batch.cells.symm) (Nat.le_refl _)
  exact output (input held) (h.shift i (r.lt.trans_eq r.batch.shifts.symm)) call r.interp

theorem Row.start (r : Row l v a es i sum coeff) (b : Room l v k)
    (stored : Stored l v sum m) (same : Unchanged m t (area l v)) :
    Inner l v sum coeff r.power 0 t :=
  (stored.keep r.width b same).start r.width r.len _

theorem Row.finish (r : Row l v a es i sum coeff)
    (next : Source l v a es (i+1) t) (inner : Inner l v sum coeff r.power 64 t) :
    Progress l v a es (i+1) t := by
  obtain ⟨eq,len⟩ := r.batch.advance r.lt r.prefixOK r.width r.interp r.len
  exact ⟨next,r.lt,_,eq,len,inner.complete⟩

#print axioms Progress.prepare
#print axioms Row.result
#print axioms Row.start
#print axioms Row.finish
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
