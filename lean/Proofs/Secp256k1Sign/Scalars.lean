import Proofs.Secp256k1Sign.ScalarLayout

namespace Crypto.Secp256k1.Sign
open Crypto.P256.ModMul (referenceValue)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def updateCells (mul add : Nat → Nat → Nat) (inv : Nat → Nat) (m : Cell → Nat) (i : Fin 9) (c : Cell) : Nat :=
  let op := scalarAt i
  if c = op.dst then
    match op.right with
    | none => inv (m op.left)
    | some b =>
      if operation (scalarSite i) = .sum then add (m op.left) (m b)
      else mul (m op.left) (m b)
  else m c

def scalarStep := updateCells (referenceValue order) (fun x y => (x+y) % order)
  (fun x => Crypto.P256.ModPow.referenceValue order x (order - 2))

def contents (r d e k square : Nat) (old : Cell → Nat) : Cell → Nat
  | .r => r
  | .d => d
  | .e => e
  | .k => k
  | .one => 1
  | .r2 => square
  | c => old c

attribute [local irreducible] referenceValue Crypto.P256.ModPow.referenceValue

def initialCells (r d e k : Nat) := contents r d e k R2

private theorem dataflow (mul add : Nat → Nat → Nat) (inv : Nat → Nat)
    (r d e k square : Nat) (old : Cell → Nat) :
    (List.finRange 9).foldl (updateCells mul add inv) (contents r d e k square old) .s =
      mul (mul (inv (mul k square)) (add (mul (mul r square) (mul d square)) (mul e square))) 1 := by
  rfl

theorem scalar_result (r d e k : Nat) (old : Cell → Nat) :
    (List.finRange 9).foldl scalarStep (initialCells r d e k old) .s = scalarCalls r d e k := by
  exact dataflow (referenceValue order) (fun x y => (x+y) % order)
    (fun x => Crypto.P256.ModPow.referenceValue order x (order - 2)) r d e k R2 old

theorem scalar_bound (m : Cell → Nat) (bounded : ∀ c, m c < order) (j : Fin 9) (c : Cell) :
    scalarStep m j c < order := by
  unfold scalarStep updateCells
  dsimp only
  split
  · split
    · unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.encodeMont
      exact Nat.mod_lt _ (by decide +kernel)
    · split
      · exact Nat.mod_lt _ (by decide +kernel)
      · exact product_lt _ _
  · exact bounded _

end Crypto.Secp256k1.Sign
