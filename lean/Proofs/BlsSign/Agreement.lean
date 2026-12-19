import Proofs.BlsSign.Projective

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsSign

open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (G1 G2 BlsError)
open EthLib.Cryptography.Bls.Signatures (SecretKey DST sign coreSign pointToSignature)
open EthLib.Exports (toResult)
open Crypto.BlsSecretKey (KeyBytes)

variable {key scalar : KeyBytes} {msg : ByteArray} {capacity : Nat} {p : G2}

def encoded (k : KeyBytes) (p : G2) : Vector UInt8 96 :=
  G2.compress (BlsG2Mul.reference (ofLE k) p)

theorem parsed (h : BlsSecretKey.reference key = some scalar) :
    ∃ sk, SecretKey.fromBytes (packBytes key) = .ok sk ∧ scalar = toLE 32 sk.val.val := by
  unfold BlsSecretKey.reference at h
  cases eq : SecretKey.fromBytes (packBytes key) with
  | error e => rw [eq] at h; contradiction
  | ok sk =>
    rw [eq] at h
    exact ⟨sk,rfl,Option.some.inj h.symm⟩

theorem signs (sk : SecretKey) (h : BlsHashToG2Point.represents msg DST p) :
    sign sk msg = .ok (encoded (toLE 32 sk.val.val) p) := by
  obtain ⟨q,ok,agree⟩ := h
  have bound : sk.val.val < 2^256 := lt_trans sk.val.val_lt (by decide +kernel)
  have product := compressed (multiply agree (hash_valid ok) sk.val.val bound)
  unfold encoded
  rw [ofLE_toLE,Nat.mod_eq_of_lt (show sk.val.val < 256^32 from bound),product]
  unfold BlsHashToG2Point.reference at ok
  unfold sign coreSign
  rw [ok]
  rfl

theorem bind_key (sk : SecretKey) (f : SecretKey → EthLib.Exports.Result ByteArray) :
    (toResult (ε := BlsError) none (.ok sk) >>= f) = f sk := rfl

theorem export_ok (h : BlsSecretKey.reference key = some scalar)
    (result : BlsHashToG2Point.represents msg DST p) :
    reference key msg = .ok (packBytes (encoded scalar p)) := by
  obtain ⟨sk,ok,rfl⟩ := parsed h
  unfold reference EthLib.Cryptography.Bls.Exports.signExport
  rw [ok,bind_key]
  rw [signs sk result]
  rfl

theorem export_invalid (h : BlsSecretKey.reference key = none) (msg : ByteArray) :
    ∃ e, reference key msg = .error e := by
  unfold BlsSecretKey.reference at h
  unfold reference EthLib.Cryptography.Bls.Exports.signExport
  cases eq : SecretKey.fromBytes (packBytes key) with
  | error e => exact ⟨_,rfl⟩
  | ok sk => rw [eq] at h; contradiction

theorem export_failed (h : BlsSecretKey.reference key = some scalar) {err : BlsError}
    (bad : BlsHashToG2Point.reference msg DST = .error err) :
    reference key msg = toResult none (.error err) := by
  obtain ⟨sk,ok,rfl⟩ := parsed h
  have miss : sign sk msg = .error err := by
    unfold BlsHashToG2Point.reference at bad
    unfold sign coreSign
    rw [bad]
    rfl
  unfold reference EthLib.Cryptography.Bls.Exports.signExport
  rw [ok,bind_key]
  rw [miss]
  rfl

theorem invalid (h : BlsSecretKey.reference key = none) :
    status key msg capacity = 4#64 := by rw [status,h]; rfl

theorem short (h : BlsSecretKey.reference key = some scalar) (lt : capacity < required msg) :
    status key msg capacity = 1#64 := by rw [status,h,if_pos (show (some scalar).isSome = true from rfl),if_pos lt]; rfl

theorem adequate (h : BlsSecretKey.reference key = some scalar) (fits : required msg ≤ capacity) :
    status key msg capacity = BlsHashToG2Point.status msg DST := by
  rw [status,h,if_pos (show (some scalar).isSome = true from rfl),if_neg (Nat.not_lt.mpr fits)]

theorem sufficient (fits : required msg ≤ capacity) : status key msg capacity ≠ 1#64 := by
  cases h : BlsSecretKey.reference key with
  | none => rw [invalid h]; decide
  | some k =>
    rw [adequate h fits,BlsHashToG2Point.status]
    split <;> decide

#print axioms parsed
#print axioms signs
#print axioms bind_key
#print axioms export_ok
#print axioms export_invalid
#print axioms export_failed
#print axioms invalid
#print axioms short
#print axioms adequate
#print axioms sufficient

end Crypto.BlsSign
