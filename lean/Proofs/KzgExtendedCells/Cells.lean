import Proofs.KzgExtendedCells.Reference

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ExtendedCells

open Crypto.Baseline (Region)
open Crypto.Kzg.BatchInverse (slot words)
open Crypto.Kzg.Fft (cells Represents encoded read_encoded)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (Cell cosetEvalsToCell cellsOfExtendedEvaluations blsFieldToBytes)

/-- Each cell contains 64 consecutive big-endian scalars, with no length or padding. -/
def readCell (r : Region) (m : Arm64.Memory) (i : Nat) : Cell :=
  (Vector.ofFn fun j : Fin 64 => readBytes m (slot r (i*64+j.val)).base 32).flatten

def readCells (r : Region) (m : Arm64.Memory) : Array Cell :=
  (Array.range 128).map (readCell r m)

def Written (r : Region) (m : Arm64.Memory) (v : Vector Fr 8192) (n : Nat) :=
  ∀ (j : Nat) (_ : j < n) (hj : j < 8192), readBytes m (slot r j).base 32 = blsFieldToBytes v[j]

variable {r : Region} {m : Arm64.Memory} {v : Vector Fr 8192}

theorem cell_at (w : Written r m v 8192) (i : Nat) (h : i < 128) :
    readCell r m i = cosetEvalsToCell (v.toArray.extract (i * 64) ((i+1)*64)) := by
  unfold readCell cosetEvalsToCell
  apply congrArg (fun a : Vector (Vector UInt8 32) 64 => a.flatten)
  apply Vector.ext
  intro j hj
  change j < 64 at hj
  have hi : j < (v.toArray.extract (i*64) ((i+1)*64)).size := by
    rw [Array.size_extract,Vector.size_toArray]
    omega
  simp only [EthLib.Cryptography.Kzg.Constants.FIELD_ELEMENTS_PER_CELL, Vector.getElem_ofFn,
    hi, dif_pos, Array.getElem_extract]
  exact w (i*64+j) (by omega) (by omega)

theorem all_cells (w : Written r m v 8192) :
    readCells r m = cellsOfExtendedEvaluations v.toArray := by
  apply Array.ext
  · simp only [readCells,cellsOfExtendedEvaluations,Array.size_map,Array.size_range]
    rfl
  intro i hi hj
  simp only [readCells, Array.size_map, Array.size_range] at hi
  simp only [readCells, cellsOfExtendedEvaluations,Array.getElem_map,Array.getElem_range]
  exact cell_at w i hi

structure Answer (input poly table output : Region) (initial final : Arm64.Memory) : Prop where
  evaluations : words poly final 0 8192 =
    (ExtendedCells.evaluations (words input initial 0 4096)).toList.map encodeValue
  roots : RootsOfUnity.Prefix final table.base 8192 8192
  bytes : readCells output final = reference (words input initial 0 4096)

theorem result {input poly table output : Region} {initial final : Arm64.Memory} {x : Vector Fr 4096}
    (data : Represents (cells input initial) x)
    (evaluated : Represents (cells poly final) (extended x))
    (powers : RootsOfUnity.Prefix final table.base 8192 8192)
    (done : Written output final (extended x) 8192) : Answer input poly table output initial final := by
  have eq : (extended x).toArray = evaluations (words input initial 0 4096) :=
    (extended_eq x).trans (congrArg evaluations (read_encoded data).symm)
  refine ⟨?_,powers,?_⟩
  · exact (read_encoded (n := 8192) (y := extended x) evaluated).trans
      (congrArg (fun a : Array Fr => a.toList.map encodeValue) eq)
  · exact (all_cells done).trans (congrArg cellsOfExtendedEvaluations eq)

#print axioms result
end Crypto.Kzg.ExtendedCells
