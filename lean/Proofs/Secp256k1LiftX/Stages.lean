import Proofs.Secp256k1LiftX.Plan

namespace Crypto.Secp256k1.LiftX

inductive Phase where
  | root
  | init (one : Bool)
  | copy (y : Bool)
  | parity
  | success

inductive Action where
  | block (part : Phase) (next : Nat)
  | call (i : CallIndex)

end Crypto.Secp256k1.LiftX
