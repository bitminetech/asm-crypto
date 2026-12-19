import Proofs.Secp256k1Verify.ScalarLayout

namespace Crypto.Secp256k1.Verify
open Sign (order R2 product_lt)
open Crypto.P256.ModMul (referenceValue)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def updateCells (mul : Nat → Nat → Nat) (inv : Nat → Nat) (m : Cell → Nat) (i : Fin 8) (c : Cell) : Nat :=
  let op := scalarAt i
  if c = op.dst then
    match op.right with
    | none => inv (m op.left)
    | some b =>
      mul (m op.left) (m b)
  else m c

def scalarStep := updateCells (referenceValue order)
  (fun x => Crypto.P256.ModPow.referenceValue order x (order - 2))

def contents (r s e square : Nat) (old : Cell → Nat) : Cell → Nat
  | .r => r
  | .s => s
  | .e => e
  | .one => 1
  | .r2 => square
  | c => old c

attribute [local irreducible] referenceValue Crypto.P256.ModPow.referenceValue

def initialCells (r s e : Nat) := contents r s e R2

private theorem dataflow (mul : Nat → Nat → Nat) (inv : Nat → Nat)
    (r s e square : Nat) (old : Cell → Nat) :
    let out := (List.finRange 8).foldl (updateCells mul inv) (contents r s e square old)
    let w := inv (mul s square)
    out .u1 = mul (mul (mul e square) w) 1 ∧ out .u2 = mul (mul (mul r square) w) 1 := by
  exact ⟨rfl,rfl⟩

theorem scalar_result (r s e : Nat) (old : Cell → Nat) :
    let out := (List.finRange 8).foldl scalarStep (initialCells r s e old)
    out .u1 = quotient e (inverse s) ∧ out .u2 = quotient r (inverse s) := by
  exact dataflow (referenceValue order)
    (fun x => Crypto.P256.ModPow.referenceValue order x (order - 2)) r s e R2 old

theorem scalar_bound (m : Cell → Nat) (bounded : ∀ c, m c < order) (j : Fin 8) (c : Cell) :
    scalarStep m j c < order := by
  unfold scalarStep updateCells
  dsimp only
  split
  · split
    · unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.encodeMont
      exact Nat.mod_lt _ (by decide +kernel)
    · exact product_lt _ _
  · exact bounded _

end Crypto.Secp256k1.Verify
