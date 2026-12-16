import Proofs.KzgQuotientInDomain.Bytes

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Region)
open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.BatchInverse (slot words words_length residue)
open Crypto.Kzg.FrInverse (encodeValue encode)
open Crypto.KzgBitReversal (address offset Index)
open EthLib.Cryptography.Bls (Fr)

def Generated (r : Region) (m : Arm64.Memory) : Prop :=
  ∀ (i : Index 12) (j : Fin 32), UInt8.ofBitVec (m.read8 (address r.base i j)) =
    (Domain.reference[i.val]'(by rw [Domain.reference_size];exact i.isLt))[j.val]

theorem read_point {r : Region} {m : Arm64.Memory} (h : Generated r m) (i : Index 12) :
    readBytes m (slot r i.val).base 32 =
      Domain.reference[i.val]'(by rw [Domain.reference_size];exact i.isLt) := by
  apply Vector.ext
  intro j hj
  specialize h i ⟨j,hj⟩
  simpa only [readBytes,Vector.getElem_ofFn,slot,Crypto.HMACSHA256.regionSlice,
    address,offset,Nat.mul_comm 32,BitVec.ofNat_add,BitVec.add_assoc] using h

theorem values_aux {r : Region} {m : Arm64.Memory} (ws : Array Fr) (len : ws.size = 4096)
    (read : ∀ i : Index 12, readBytes m (slot r i.val).base 32 =
      (ws.map encode)[i.val]'(by rw [Array.size_map,len];exact i.isLt)) :
    words r m 0 4096 = ws.toList.map encodeValue := by
  apply List.ext_getElem
  · rw [words_length,List.length_map,Array.length_toList,len]
  · intro i hi hj
    have lt : i < 4096 := by simpa only [words_length] using hi
    have at_i := read ⟨i,lt⟩
    dsimp only at at_i
    rw [get_words _ _ _ _ _ lt,Nat.zero_add,read_scalar,at_i,List.getElem_map]
    rw [Array.getElem_map,encoded,Array.getElem_toList]

theorem values {r : Region} {m : Arm64.Memory} (h : Generated r m) :
    words r m 0 4096 = domain.map encodeValue :=
  values_aux (r := r) (m := m) (EthLib.Cryptography.Kzg.rootsOfUnityBrp 4096)
    (by simpa only [domain,Array.length_toList] using domain_length) (read_point h)

#print axioms values
end Crypto.Kzg.QuotientInDomain
