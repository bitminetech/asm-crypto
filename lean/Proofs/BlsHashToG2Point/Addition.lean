import Proofs.BlsHashToG2Point.Room
import Proofs.BlsG2Add.MemoryPlan

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.BlsG2Add (source inputValue)
open Crypto.BlsG2Mul (Canonical)
open Crypto.BlsFp6Mul (reduced)

def sideIndex (b : Bool) : Fin 2 := if b then 1 else 0

def AddInputs (l : Layout) (m : Arm64.Memory) :=
  ∀ i, Canonical m (l.addr (.q i))

variable {l : Layout} {m : Arm64.Memory} {a b : Fp2 × Fp2}

theorem Images.canonical (h : Images l m a b) : AddInputs l m := by
  intro i
  by_cases zero : i = 0
  · subst i
    exact h.left.canonical
  · have one : i = 1 := by omega
    subst i
    exact h.right.canonical

theorem AddInputs.ready (h : AddInputs l m) {r : BlsG2Add.Layout}
    (src : ∀ side, BlsG2Add.source r side = l.addr (.q (sideIndex side))) :
    ∀ side i, reduced (inputValue r m side i) := by
  intro side i
  change reduced (BlsFp6Neg.readFp2 m (BlsG2Add.source r side + BitVec.ofNat 64 ((96 : Nat) * i.val))).values
  rw [src]
  exact h _ i

#print axioms Images.canonical
#print axioms AddInputs.ready

end Crypto.BlsHashToG2Point
