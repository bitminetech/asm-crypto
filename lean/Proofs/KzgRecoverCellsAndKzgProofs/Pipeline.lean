import Proofs.KzgRecoverCellsAndKzgProofs.Vanishing

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open EthLib.Cryptography.Kzg (addPolynomialcoeff multiplyPolynomialcoeff vanishingPolynomialcoeff
  PolynomialCoeff constructVanishingPolynomial)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Montgomery

namespace Pipeline

open EthLib.Cryptography.Kzg (CellIndex CosetEvals cell_slot_lt computeRootsOfUnity
  fftField cosetFftField recoverPolynomialcoeff cellToCosetEvals)
open EthLib.Cryptography.Kzg.BitReversal (bitReversalPermutation)
open EthLib.Cryptography.Kzg.Constants
open Crypto.Reference.KzgCellIndices (indexValue)
open BatchImages.ArrayLengths (parsed_size fft_size shift_size)

abbrev Block := Vector Fr FIELD_ELEMENTS_PER_EXT_BLOB

def put (ci : Nat) (cell : CosetEvals) (valid : ci < CELLS_PER_EXT_BLOB)
    (acc : Block) (j : Fin FIELD_ELEMENTS_PER_CELL) :=
  let v := if hj : j.val < cell.size then cell[j.val] else Fr.zero
  acc.set (ci * FIELD_ELEMENTS_PER_CELL + j.val) v (cell_slot_lt valid j.isLt)

def scatter (acc : Block) (row : CellIndex × CosetEvals) :=
  if hci : row.1 < CELLS_PER_EXT_BLOB then
    (Array.finRange FIELD_ELEMENTS_PER_CELL).foldl (put row.1 row.2 hci) acc
  else acc

def empty : Block := Vector.replicate FIELD_ELEMENTS_PER_EXT_BLOB Fr.zero

def filled (v : Input) (cells : Array CosetEvals) :=
  ((v.indices.map indexValue).toArray.zip cells).foldl scatter empty

def extended (v : Input) (cells : Array CosetEvals) :=
  bitReversalPermutation (filled v cells).toArray

def absent (v : Input) := missing (v.indices.map indexValue)
def zeroCoeff (v : Input) := Vanishing.polynomial (absent v)
def roots := computeRootsOfUnity FIELD_ELEMENTS_PER_EXT_BLOB
def zeroEval (v : Input) := fftField (zeroCoeff v) roots
def times (v : Input) (cells : Array CosetEvals) := Array.zipWith (· * ·) (zeroEval v) (extended v cells)
def numerator (v : Input) (cells : Array CosetEvals) := fftField (times v cells) roots true
def shifted (v : Input) (cells : Array CosetEvals) := cosetFftField (numerator v cells) roots
def denominator (v : Input) := cosetFftField (zeroCoeff v) roots
def inverse (v : Input) := Fr.batchInverse (denominator v)
def quotient (v : Input) (cells : Array CosetEvals) := Array.zipWith (· * ·) (shifted v cells) (inverse v)
def restored (v : Input) (cells : Array CosetEvals) := cosetFftField (quotient v cells) roots true

variable {v : Input} {cells : Array CosetEvals}

theorem recover (h : Ready v) (parsed : v.cells.mapM cellToCosetEvals = .ok cells) :
    recoverPolynomialcoeff (v.indices.map indexValue).toArray cells =
      .ok ((restored v cells).extract 0 FIELD_ELEMENTS_PER_BLOB) := by
  have sz := (parsed_size _ _ parsed).trans h.lengths
  have poly := Vanishing.vanishing _ (valid_missing _ h.lo h.valid h.ordered)
  unfold missing at poly
  rw [recoverPolynomialcoeff,if_neg (by simp [sz])]
  dsimp only
  rw [poly]
  rfl

theorem recovered {coeff : Vector Fr 4096} (h : Ready v)
    (parsed : v.cells.mapM cellToCosetEvals = .ok cells)
    (read : (restored v cells).extract 0 FIELD_ELEMENTS_PER_BLOB = coeff.toArray) :
    Recovered v coeff := by
  refine ⟨cells,parsed,?_⟩
  rw [recover h parsed,read]

#print axioms recover
#print axioms recovered
end Pipeline
end Crypto.Kzg.RecoverCellsAndKzgProofs
