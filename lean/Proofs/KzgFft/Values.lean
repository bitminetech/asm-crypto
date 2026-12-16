import Proofs.KzgFft.Finish
import Proofs.KzgQuotientInDomain.Bytes

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Crypto.Kzg.Fft
open Crypto.Baseline (Region)
open Crypto.Kzg.BatchInverse (words words_length residue slot)
open Crypto.Kzg.QuotientInDomain (get_words read_scalar)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encode_decodeValue)
open Crypto.Kzg.FrSub (modulus)
open Crypto.KzgBitReversal (address offset entries reversed Index)
open EthLib.Cryptography.Bls (Fr)

variable {k n : Nat} {r : Region} {m t : Arm64.Memory} {x roots : Vector Fr (2^k)}

def cells (r : Region) (m : Arm64.Memory) : Cells :=
  fun i => residue m (slot r i).base

def values (r : Region) (m : Arm64.Memory) (n : Nat) : Vector Fr n :=
  Vector.ofFn fun i => decodeValue (cells r m i)

def Canonical (r : Region) (m : Arm64.Memory) (n : Nat) :=
  ∀ i, i < n → cells r m i < modulus

theorem Canonical.rep (c : Canonical r m n) :
    Represents (cells r m) (values r m n) := by
  intro i hi
  rw [values,Vector.getElem_ofFn]
  exact (encode_decodeValue _ (c i hi)).symm

theorem read_encoded {y : Vector Fr n} (h : Represents (cells r m) y) :
    words r m 0 n = encoded y := by
  unfold encoded
  apply List.ext_getElem
  · simp [words_length]
  intro i hi hj
  rw [words_length] at hi
  rw [get_words _ _ _ _ _ hi,Nat.zero_add,List.getElem_map,Array.getElem_toList]
  exact h i hi

def Reversed (r : Region) (m t : Arm64.Memory) (k : Nat) : Prop :=
  entries (bits := k) (stride := 32) r.base t.read8 =
    Crypto.KzgBitReversal.reference (entries r.base m.read8)

theorem Reversed.read (h : Reversed r m t k) (i : Index k) :
    cells r t i = cells r m (reversed k i) := by
  rw [cells,cells,read_scalar,read_scalar]
  apply congrArg EthLib.Base.ByteOrder.ofLE
  apply Vector.ext
  intro j hj
  have q : t.read8 (address r.base i (⟨j,hj⟩ : Fin 32)) =
      m.read8 (address r.base (reversed k i) (⟨j,hj⟩ : Fin 32)) :=
    congrFun (congrFun h i) ⟨j,hj⟩
  simpa only [Crypto.ChaCha20.readBytes,Vector.getElem_ofFn,slot,Crypto.HMACSHA256.regionSlice,
    address,offset,Nat.mul_comm 32,BitVec.ofNat_add,BitVec.add_assoc] using congrArg UInt8.ofBitVec q

theorem Reversed.rep (h : Reversed r m t k) (a : Represents (cells r m) x) :
    Represents (cells r t) (permute x) := by
  intro i hi
  rw [permute,Vector.getElem_ofFn]
  exact (h.read ⟨i,hi⟩).trans (a _ (reversed k ⟨i,hi⟩).isLt)

theorem read_twiddle {a : Cells} (rep : Represents a roots) (inv : Bool)
    (i : Nat) (hi : i < 2^k) :
    a (rootIndex (2^k) i inv) = encodeValue (table roots inv)[i] := by
  rw [table,Vector.getElem_ofFn]
  exact rep _ (rootIndex_lt ⟨i,hi⟩ inv)

theorem read_reference {rr : Region} {inv : Bool}
    (a : Represents (cells r m) x) (b : Represents (cells rr m) roots)
    (out : Represents (cells r t) (transform x roots inv)) :
    words r t 0 (2^k) = reference (words r m 0 (2^k)) (words rr m 0 (2^k)) inv := by
  rw [read_encoded out,read_encoded a,read_encoded b,reference_output]

#print axioms read_reference
#print axioms Reversed.rep
end Crypto.Kzg.Fft
