import Reference.BlsFinalExponentiation
import Proofs.BlsFinalExponentiation.Capacity
import Proofs.BlsFp6Neg.Limbs

open Crypto.BlsFinalExponentiation
open Crypto.BlsFp12Conjugate (Element)
open Crypto.BlsFp6Neg (Coefficients)
open Crypto.BlsFpNeg (Words)

set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

private def words (n : Nat) : Words :=
  ⟨BitVec.ofNat 64 n, BitVec.ofNat 64 (n >>> 64), BitVec.ofNat 64 (n >>> 128),
    BitVec.ofNat 64 (n >>> 192), BitVec.ofNat 64 (n >>> 256), BitVec.ofNat 64 (n >>> 320)⟩

private def fp6 (a b c d e f : Nat) : Coefficients :=
  ⟨⟨words a, words b⟩, ⟨words c, words d⟩, ⟨words e, words f⟩⟩

private def constant (a : Nat) : Element := ⟨(fp6 a 0 0 0 0 0).bytes,(fp6 0 0 0 0 0 0).bytes⟩

private def montgomeryOne := 2 ^ 384 % EthLib.Cryptography.Bls.Fp.modulus

#guard reference (constant 0) == (((0,0),(0,0),(0,0)),((0,0),(0,0),(0,0)))
#guard reference (constant montgomeryOne) == (((montgomeryOne,0),(0,0),(0,0)),((0,0),(0,0),(0,0)))

example : status 8 = 1 ∧ status 2880 = 1 ∧ status 2887 = 1 ∧ status 2888 = 0 ∧ status 2896 = 0 := by
  decide +kernel
