import Proofs.Secp256k1Verify.Sites
import Proofs.Secp256k1Verify.Arithmetic

namespace Crypto.Secp256k1.Verify

inductive Cell where
  | r | s | e | w | u1 | u2 | t | one | r2
  deriving DecidableEq

def Cell.offset : Cell → Nat
  | .r => 544
  | .s => 576
  | .e => 608
  | .w => 640
  | .u1 => 672
  | .u2 => 704
  | .t => 736
  | .one => 768
  | .r2 => 800

structure Scalar where
  left : Cell
  right : Option Cell
  dst : Cell

def scalarAt (j : Fin 8) : Scalar :=
  match j.val with
  | 0 => ⟨.s,some .r2,.t⟩
  | 1 => ⟨.t,none,.w⟩
  | 2 => ⟨.e,some .r2,.t⟩
  | 3 => ⟨.t,some .w,.s⟩
  | 4 => ⟨.s,some .one,.u1⟩
  | 5 => ⟨.r,some .r2,.t⟩
  | 6 => ⟨.t,some .w,.s⟩
  | _ => ⟨.s,some .one,.u2⟩

def scalarSite (j : Fin 8) : Fin 13 := ⟨j.val + 1, by omega⟩

theorem scalar_layout : ∀ j : Fin 8,
    operation (scalarSite j) = (if j.val = 1 then .power else .product) ∧
    ((scalarAt j).right = none ↔ j.val = 1) := by decide +kernel

end Crypto.Secp256k1.Verify
