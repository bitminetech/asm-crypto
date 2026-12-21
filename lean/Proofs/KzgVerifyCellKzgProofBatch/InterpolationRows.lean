import Proofs.KzgVerifyCellKzgProofBatch.InterpolationSpace

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 36000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator

open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof interpolateCosetEvals)
open EthLib.Cryptography.Bls (Fr)
open BatchImages.ArrayLengths (parsed_size)

variable {a : Values} {v : Input} {cs : Array KZGCommitment} {es : Array CosetEvals}
  {ps : Array KZGProof} {i : Nat} {sum coeff : Array Fr}

def rows (a : Values) (es : Array CosetEvals) := a.shifts.zip (es.zip a.powers)

def prefixSum (a : Values) (es : Array CosetEvals) (i : Nat) :=
  ((rows a es).toList.take i).foldlM addRow (Array.replicate 64 Fr.zero)

structure Batch (a : Values) (v : Input) (es : Array CosetEvals) : Prop where
  shifts : a.shifts.size = v.commitments.size
  powers : a.powers.size = v.commitments.size
  cells : es.size = v.commitments.size
  width : ∀ i (h : i < es.size), es[i].size = 64
  result : (rows a es).foldlM addRow (Array.replicate 64 Fr.zero) = .ok a.sum

theorem batch (ok : Values.Valid v cs es ps a) : Batch a v es := by
  refine ⟨?_,(Linear.lengths ok .proofs).2.2,(parsed_size _ _ ok.cellsOK).trans ok.cells,?_,ok.sumOK⟩
  · rw [parsed_size _ _ ok.shiftsOK,List.size_toArray,List.length_map,ok.indices]
  · intro j h
    obtain ⟨cell,_,parsed⟩ := BatchImages.CellParsing.source ok.cellsOK (Array.getElem_mem h)
    exact cell_width cell _ parsed

theorem initial (a : Values) (es : Array CosetEvals) :
    prefixSum a es 0 = .ok (Array.replicate 64 Fr.zero) := rfl

theorem Batch.size (h : Batch a v es) : (rows a es).toList.length = v.commitments.size := by
  simp [rows,h.shifts,h.powers,h.cells]

theorem Batch.interpolate (h : Batch a v es) (lt : i < v.commitments.size) :
    ∃ coeff, interpolateCosetEvals (a.shifts[i]'(lt.trans_eq h.shifts.symm))
      (es[i]'(lt.trans_eq h.cells.symm)) = .ok coeff ∧ coeff.size = 64 :=
  interpolated _ _ (h.width i _)

theorem Batch.advance (h : Batch a v es) (lt : i < v.commitments.size)
    (prior : prefixSum a es i = .ok sum) (width : sum.size = 64)
    (interp : interpolateCosetEvals (a.shifts[i]'(lt.trans_eq h.shifts.symm))
      (es[i]'(lt.trans_eq h.cells.symm)) = .ok coeff) (len : coeff.size = 64) :
    let next := accumulate sum coeff (a.powers[i]'(lt.trans_eq h.powers.symm))
    prefixSum a es (i+1) = .ok next ∧ next.size = 64 := by
  have hit := lt.trans_eq h.size.symm
  have done := step sum coeff _ _ (a.powers[i]'(lt.trans_eq h.powers.symm)) interp width len
  unfold prefixSum at prior ⊢
  rw [List.take_succ_eq_append_getElem hit,List.foldlM_append,prior]
  simp only [rows,Array.getElem_toList,Array.getElem_zip]
  refine ⟨?_,done.2⟩
  simp [List.foldlM_cons,addRow]
  exact done.1

theorem Batch.finish (h : Batch a v es) :
    prefixSum a es v.commitments.size = .ok a.sum := by
  rw [prefixSum,List.take_of_length_le h.size.le,Array.foldlM_toList]
  exact h.result

#print axioms batch
#print axioms initial
#print axioms Batch.size
#print axioms Batch.interpolate
#print axioms Batch.advance
#print axioms Batch.finish
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
