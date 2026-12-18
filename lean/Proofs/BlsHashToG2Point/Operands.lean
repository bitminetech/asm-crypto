import Proofs.BlsHashToG2Point.Pipeline

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Address)

def Phase.Operands (l : Layout) (a b c : Address) : Phase → Prop
  | .field0 => a = l.addr (.chunk 0) ∧ b = l.addr (.limb 0)
  | .field1 => a = l.addr (.chunk 1) ∧ b = l.addr (.limb 1)
  | .field2 => a = l.addr (.chunk 2) ∧ b = l.addr (.limb 2)
  | .field3 => a = l.addr (.chunk 3) ∧ b = l.addr (.limb 3)
  | .swu0 => a = l.addr (.xy 0) ∧ b = l.addr (.u 0)
  | .swu1 => a = l.addr (.xy 1) ∧ b = l.addr (.u 1)
  | .iso0 => a = l.addr (.xy 0) ∧ b = l.addr (.q 0)
  | .iso1 => a = l.addr (.xy 1) ∧ b = l.addr (.q 1)
  | .add => a = l.addr (.q 0) ∧ b = l.addr (.q 1) ∧ c = l.addr .sum
  | .clear => a = l.addr .sum ∧ b = l.addr .clear ∧ c = l.point
  | _ => False

theorem Phase.Operands.live {l : Layout} {a b c : Address} {i : Phase}
    (args : i.Operands l a b c) : 0 < i.remaining := by
  cases i <;> first | decide | exact False.elim args

#print axioms Phase.Operands.live

end Crypto.BlsHashToG2Point
