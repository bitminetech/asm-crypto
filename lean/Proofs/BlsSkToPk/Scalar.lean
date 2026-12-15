import Proofs.BlsSkToPk.Place

namespace Crypto.BlsSkToPk

open Crypto.Poly1305 (Word)
open Crypto.BlsSecretKey (KeyBytes keyValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.Kzg.FrFromDigest (digestAt digestWords digest_words_value)
open EthLib.Base.ByteOrder (toLE ofLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

set_option maxRecDepth 17000
set_option maxHeartbeats 2000000

def accepted (key : KeyBytes) := (BlsSecretKey.reference key).isSome

theorem accepted_iff (key : KeyBytes) :
    accepted key = true ↔ keyValue key ≠ 0 ∧ keyValue key < Fr.modulus := by
  unfold accepted
  rw [BlsSecretKey.reference_eq]
  split <;> simp_all

theorem accepted_status (key : KeyBytes) :
    status key = if accepted key then 0#64 else 4#64 := status_eq _

theorem public_decision {x y : KeyBytes} (h : status x = status y) : accepted x = accepted y := by
  rw [accepted_status,accepted_status] at h
  cases hx : accepted x <;> cases hy : accepted y <;> simp_all

theorem accepted_result {key : KeyBytes} (ok : accepted key = true) :
    reference key = some (EthLib.Cryptography.Bls.G1.compress
      (BlsG1Mul.reference (keyValue key) generator)) := by
  have h := (accepted_iff key).mp ok
  have bound : keyValue key < 256^32 := lt_trans h.2 (by decide +kernel)
  rw [reference_eq,BlsSecretKey.reference_eq,if_pos h,Option.map_some,encoded,ofLE_toLE,Nat.mod_eq_of_lt bound]

theorem rejected_result {key : KeyBytes} (bad : accepted key = false) : reference key = none := by
  unfold accepted at bad
  rw [reference_eq]
  cases h : BlsSecretKey.reference key <;> simp_all

def parsed (m : Arm64.Memory) (keyPtr dst : Word) : Arm64.Memory :=
  if accepted (digestAt m keyPtr) then writeLimbs m dst (digestWords m keyPtr) else m

theorem parsed_scalar (m : Arm64.Memory) (keyPtr sp : Word) (ok : accepted (digestAt m keyPtr) = true) :
    (readLimbs (parsed m keyPtr sp) sp).value = keyValue (digestAt m keyPtr) := by
  rw [parsed,if_pos ok,Crypto.P256.PointLoad.read_written_limbs]
  exact digest_words_value _ _

end Crypto.BlsSkToPk
