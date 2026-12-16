import Proofs.KzgBatchInverse.Request
import Proofs.KzgQuotientInDomain.Zero
import Proofs.KzgBitReversal.Layout
import Proofs.ChaCha20.BlockMemory
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region)
open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.BatchInverse (words residue slot words_length)
open Crypto.Kzg.FrInverse (encode encodeValue encoded_canonical)
open Crypto.P256.ModAdd (Words B)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

private theorem append_nat {n k : Nat} (hi : BitVec n) (lo : BitVec k) :
    (hi ++ lo).toNat = 2 ^ k * hi.toNat + lo.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,
    Nat.shiftLeft_eq, Nat.mul_comm hi.toNat]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem read_scalar (m : Arm64.Memory) (p : Address) :
    residue m p = ofLE (readBytes m p 32) := by
  simp only [residue,readLimbs,Words.value,B,ofLE,readBytes,← Array.foldr_toList,
    Vector.toArray_ofFn,Array.toList_ofFn,List.ofFn_succ,List.ofFn_zero,List.foldr_cons,
    List.foldr_nil,Fin.val_succ,Fin.val_zero,UInt8.toNat_ofBitVec,Arm64.Memory.read64,
    ← BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_zero,Nat.reduceAdd,Nat.reduceMul]
  repeat' rw [append_nat]
  ring

theorem encoded (v : Fr) : ofLE (encode v) = encodeValue v := by
  rw [encode,ofLE_toLE,Nat.mod_eq_of_lt]
  exact (encoded_canonical v).trans (by decide)

theorem get_words (a : Region) (m : Arm64.Memory) (i n j : Nat) (h : j < n) :
    (words a m i n)[j]'(by rw [words_length]; exact h) = residue m (slot a (i+j)).base := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have e := ih (i+1) j (by omega)
      rw [show i + 1 + j = i + (j+1) by omega] at e
      exact e

#print axioms read_scalar
end Crypto.Kzg.QuotientInDomain
