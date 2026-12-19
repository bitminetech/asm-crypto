import Models.Secp256k1VerifyImage

namespace Crypto.Secp256k1.Verify

inductive Child where
  | lift | multiply | affine | product | addition | power
  deriving DecidableEq

def operation (i : Fin 13) : Child :=
  match i.val with
  | 0 => .lift
  | 2 => .power
  | 9 | 10 => .multiply
  | 11 => .addition
  | 12 => .affine
  | _ => .product

end Crypto.Secp256k1.Verify
