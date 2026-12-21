import Proofs.KzgVerifyCellKzgProofBatch.LinearProofs
import Proofs.KzgRootsOfUnity.Output
import Proofs.KzgBitReversal.Layout

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
open Crypto.KzgBitReversal (Index reversed)
open EthLib.Cryptography.Kzg (computeRootsOfUnity rootsOfUnityBrp size_computeRootsOfUnity
  size_rootsOfUnityBrp KZGCommitment CosetEvals KZGProof)
open EthLib.Cryptography.Kzg.BitReversal (reverseBits bitReversalPermutation)
open EthLib.Cryptography.Kzg.Constants (FIELD_ELEMENTS_PER_CELL FIELD_ELEMENTS_PER_EXT_BLOB)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Reference.KzgCellIndices (indexValue)

def cellIndex (i : Fin 128) : Index 13 := ⟨64 * i.val, by have := i.isLt; omega⟩

theorem reversal : ∀ i : Fin 128, reverseBits (64 * i.val) 8192 = (reversed 13 (cellIndex i)).val := by
  decide +kernel

private theorem permuted {α : Type} (data : Array α) (shape : data.size = 8192) (i : Fin 128) :
    (bitReversalPermutation data)[64 * i.val]'(by
      simp only [bitReversalPermutation, Array.size_ofFn, shape]; exact (cellIndex i).isLt) =
    data[(reversed 13 (cellIndex i)).val]'(by rw [shape]; exact (reversed 13 (cellIndex i)).isLt) := by
  simp only [bitReversalPermutation, Array.getElem_ofFn, shape, reversal i]

def value (i : Fin 128) : Fr :=
  Fr.powNat (RootsOfUnity.root 8192) (reversed 13 (cellIndex i)).val

theorem reference (i : Fin 128) : shiftAt i.val = .ok (value i) := by
  have bound : FIELD_ELEMENTS_PER_CELL * i.val < (rootsOfUnityBrp FIELD_ELEMENTS_PER_EXT_BLOB).size := by
    rw [size_rootsOfUnityBrp]; exact (cellIndex i).isLt
  have good := RootsOfUnity.decode_reference_at FIELD_ELEMENTS_PER_EXT_BLOB (reversed 13 (cellIndex i))
  rw [RootsOfUnity.reference_at,RootsOfUnity.decode_encode] at good
  simp only [shiftAt,dif_pos bound]
  apply congrArg Except.ok
  have natural := permuted (computeRootsOfUnity FIELD_ELEMENTS_PER_EXT_BLOB)
    (size_computeRootsOfUnity FIELD_ELEMENTS_PER_EXT_BLOB) i
  exact natural.trans good.symm

theorem selected {v : Input} {cs : Array KZGCommitment} {es : Array CosetEvals}
    {ps : Array KZGProof} {a : Values} (ok : Values.Valid v cs es ps a)
    {i : Nat} (idx : i < v.indices.length) (len : i < a.shifts.size)
    (valid : indexValue v.indices[i] < 128) :
    a.shifts[i] = value ⟨indexValue v.indices[i],valid⟩ := by
  have h := Linear.mapped ok.shiftsOK (by simpa using idx) len
  rw [List.getElem_map] at h
  exact Except.ok.inj (h.symm.trans (reference ⟨_,valid⟩))

#print axioms reversal
#print axioms reference
#print axioms selected
end Crypto.Kzg.VerifyCellKzgProofBatch.Shifts
