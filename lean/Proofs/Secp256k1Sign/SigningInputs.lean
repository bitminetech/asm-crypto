import Proofs.Secp256k1Sign.Selection
import Reference.Secp256k1PublicKey

namespace Crypto.Secp256k1.Sign
open EthLib.Cryptography.Secp256k1 (Fn)
open EthLib.Cryptography.Rfc6979 (nonceSeed)
open EthLib.Base.ByteOrder (ofBE)
open Crypto.Secp256k1.PublicKey (valid)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
attribute [local irreducible] loop reference EthLib.Cryptography.Hash.Hmac.hmac

structure SigningInputs (key hash : Vector UInt8 32) (d e : Fn) : Prop where
  secret : d.val = ofBE key.toList
  positive : 0 < d.val
  digest : e.val = ofBE hash.toList % order

variable {key hash : Vector UInt8 32} {d e : Fn}

theorem SigningInputs.of_valid (hash : Vector UInt8 32) (h : valid (ofBE key.toList) = true) :
    ∃ d e, SigningInputs key hash d e := by
  obtain ⟨pos,small⟩ := of_decide_eq_true h
  exact ⟨⟨_,small⟩,Fin.ofNat _ (ofBE hash.toList),rfl,pos,rfl⟩

theorem SigningInputs.selected (h : SigningInputs key hash d e) (x y : BitVec 256) :
    finish (loop d e 16 (nonceSeed order (ofBE key.toList) hash) ⟨false,x,y⟩).value =
      reference key hash := by
  have small : ofBE key.toList < order := h.secret ▸ d.isLt
  have key_eq : (⟨ofBE key.toList,small⟩ : Fn) = d := Fin.ext h.secret.symm
  have hash_eq : (Fin.ofNat _ (EthLib.Cryptography.Secp256k1.Ecdsa.hashToInt hash) : Fn) = e := by
    apply Fin.ext
    exact h.digest.symm
  have nz : d ≠ 0 := by
    intro eq
    have := h.positive
    rw [eq] at this
    exact Nat.lt_irrefl 0 this
  rw [← calls_eq_reference key hash x y]
  simp only [calls,dif_pos small,key_eq,if_neg nz,hash_eq]
  rw [← h.secret]
  rfl

theorem rejected_key (hash : Vector UInt8 32) (bad : valid (ofBE key.toList) = false) :
    reference key hash = .invalidKey := by
  rw [← calls_eq_reference key hash 0 0]
  simp only [calls]
  split
  · rename_i small
    have zero : ofBE key.toList = 0 := by
      have n := of_decide_eq_false bad
      exact Nat.eq_zero_of_not_pos (fun p => n ⟨p,small⟩)
    have z : (⟨ofBE key.toList,small⟩ : Fn) = 0 := Fin.ext zero
    simp only [z,if_true]
  · rfl

theorem finish_status (p : Option Pick) : (finish p).status ≠ 4 := by
  cases p with
  | none => decide
  | some p =>
    rw [finish]
    split <;> simp [Result.status]

theorem validity_status (key hash : Vector UInt8 32) :
    valid (ofBE key.toList) = decide ((reference key hash).status ≠ 4) := by
  cases h : valid (ofBE key.toList) with
  | false => rw [rejected_key hash h]; rfl
  | true =>
    obtain ⟨d,e,input⟩ := SigningInputs.of_valid hash h
    rw [← input.selected 0 0,decide_eq_true (finish_status _)]

end Crypto.Secp256k1.Sign
