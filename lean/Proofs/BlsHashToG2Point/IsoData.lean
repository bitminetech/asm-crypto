import Proofs.BlsHashToG2Point.Room
import Proofs.BlsIsoMapG2.Layout

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.BlsIsoMapG2 (Inputs canonicalInputs Parameter literal Operand)
open Crypto.BlsSimpleSwu (encoded_reduced)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.Baseline (Address)

def Table (v : Inputs) := ∀ i, i.table = true → v i = fromFp2 (literal i)

theorem Table.canonical {v : Inputs} (table : Table v) (x : reduced (v .x))
    (y : reduced (v .y)) : canonicalInputs v := by
  refine ⟨fun i => ?_,table⟩
  by_cases t : i.table = true
  · rw [table i t]
    exact encoded_reduced _
  · cases i <;> first | exact x | exact y | contradiction

variable {l : Layout} {k : Fin 2} {m n : Arm64.Memory} {r : BlsIsoMapG2.Layout}

theorem iso_parameters (src : r.inputBase false = l.addr (.xy k))
    (data : Reduced m (l.addr (.xy k)))
    (table : Table (fun i => BlsIsoMapG2.read r m (.input i))) :
    canonicalInputs (fun i => BlsIsoMapG2.read r m (.input i)) := by
  apply table.canonical
  · change reduced (readFp2 m (r.inputBase false + 0#64)).values
    rw [BitVec.add_zero,src]
    exact data.1
  · change reduced (readFp2 m (r.inputBase false + 96#64)).values
    rw [src]
    exact data.2

theorem iso_result (src : r.inputBase false = l.addr (.xy k))
    (dst : r.resultBase = l.addr (.q k))
    (val : (BlsIsoMapG2.read r n (.work 5), BlsIsoMapG2.read r n (.work 6),
      BlsIsoMapG2.read r n (.work 7)) =
      BlsIsoMapG2.reference (fun i => BlsIsoMapG2.read r m (.input i)))
    (frame : Keeps l m n (.q k)) : l.iso k m n := by
  change ((readFp2 n (r.resultBase + 0#64)).values,
    (readFp2 n (r.resultBase + 96#64)).values,(readFp2 n (r.resultBase + 192#64)).values) =
    BlsIsoMapG2.referenceValue (readFp2 m (r.inputBase false + 0#64)).values
      (readFp2 m (r.inputBase false + 96#64)).values at val
  rw [BitVec.add_zero,BitVec.add_zero,src,dst] at val
  exact ⟨val,frame⟩

#print axioms Table.canonical
#print axioms iso_parameters
#print axioms iso_result

end Crypto.BlsHashToG2Point
