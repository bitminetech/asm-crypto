import Proofs.Secp256k1Sign.Sites
import Proofs.Secp256k1Sign.Frame

namespace Crypto.Secp256k1.Sign
open Crypto.P256.ModMul (referenceValue)

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

/-- Slots occupied by scalar operands and temporaries. -/
inductive Cell where
  | d | e | k | r | s | t1 | t2 | t3 | one | r2
  deriving DecidableEq

def Cell.region : Cell → Frame.Region
  | .d => Frame.d
  | .e => Frame.e
  | .k => Frame.k
  | .r => Frame.r
  | .s => Frame.s
  | .t1 => Frame.t1
  | .t2 => Frame.t2
  | .t3 => Frame.t3
  | .one => Frame.one
  | .r2 => Frame.r2

def Cell.offset (c : Cell) := c.region.start

theorem cell_separation (a b : Cell) (ne : a ≠ b) : a.region.separate b.region = true := by
  cases a <;> cases b <;> first | contradiction | decide +kernel

structure Scalar where
  left : Cell
  right : Option Cell
  dst : Cell

def scalarAt (j : Fin 9) : Scalar :=
  match j.val with
  | 0 => ⟨.r,some .r2,.t1⟩
  | 1 => ⟨.d,some .r2,.t2⟩
  | 2 => ⟨.t1,some .t2,.t3⟩
  | 3 => ⟨.e,some .r2,.t2⟩
  | 4 => ⟨.t3,some .t2,.s⟩
  | 5 => ⟨.k,some .r2,.t2⟩
  | 6 => ⟨.t2,none,.t3⟩
  | 7 => ⟨.t3,some .s,.t1⟩
  | _ => ⟨.t1,some .one,.s⟩

def scalarSite (j : Fin 9) : Fin 14 := ⟨j.val + 5, by omega⟩
def scalarSite16 (j : Fin 9) : Fin 16 := ⟨j.val + 7, by omega⟩

def Scalar.slots (p : Scalar) :=
  [p.left.region] ++ p.right.toList.map Cell.region ++ [p.dst.region]

theorem scalar_layout : ∀ j : Fin 9,
    (scalarAt j).slots = Frame.round[j.val+2]'(by change j.val+2 < 11; omega) ∧
    Frame.ordered (Frame.saved :: (scalarAt j).slots) = true ∧
    armX86Operation (scalarSite16 j) = operation (scalarSite j) ∧
    operation (scalarSite j) =
      (if j.val = 4 then .sum else if j.val = 6 then .power else .product) ∧
    ((scalarAt j).right = none ↔ j.val = 6) := by decide +kernel

end Crypto.Secp256k1.Sign
