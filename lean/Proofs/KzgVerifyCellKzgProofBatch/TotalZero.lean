import Proofs.KzgVerifyCellKzgProofBatch.TotalPrefix

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Totals
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open BatchInverse (residue slot encode_zero)
open FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Table (Prefix)

def Zero (m : Arm64.Memory) (base : Address) (n : Nat) : Prop :=
  ∀ i < n, m.read8 (base + BitVec.ofNat 64 i) = 0

variable {m t : Arm64.Memory} {base : Address} {i n : Nat}

theorem Zero.empty (m : Arm64.Memory) (base : Address) : Zero m base 0 :=
  fun _ lt => (Nat.not_lt_zero _ lt).elim

theorem Zero.word (h : Zero m base n) (lt : i + 8 ≤ n) :
    m.read64 (base + BitVec.ofNat 64 i) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let b : Fin 8 := ⟨j / 8, by omega⟩
  have octet := h (i+b.val) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc,← read64_byte m _ b] at octet
  have bit := congrArg (fun v : BitVec 8 => v.getLsbD (j%8)) octet
  simp only [BitVec.getLsbD_extractLsb',Nat.mod_lt _ (by decide : 0 < 8),decide_true,
    Bool.true_and] at bit
  rw [show 8 * b.val + j%8 = j by dsimp [b]; omega] at bit
  rw [bit]
  simp [BitVec.getLsbD]

theorem Zero.scalar (h : Zero m base n) (lt : i + 32 ≤ n) :
    residue m (base + BitVec.ofNat 64 i) = encodeValue (0 : Fr) := by
  have word (j : Nat) (fit : j ≤ 24) :
      m.read64 (base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) = 0 := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.word (by omega)
  have a := word 0 (by decide)
  have b := word 8 (by decide)
  have c := word 16 (by decide)
  have d := word 24 (by decide)
  simp at a b c d
  rw [encode_zero]
  simp only [residue,readLimbs,a,b,c,d]
  rfl

theorem Zero.append (h : Zero m base n) (width : Nat)
    (prev : ∀ i < n, t.read8 (base + BitVec.ofNat 64 i) =
      m.read8 (base + BitVec.ofNat 64 i))
    (next : Zero t (base + BitVec.ofNat 64 n) width) : Zero t base (n+width) := by
  intro i hi
  by_cases prior : i < n
  · exact (prev i prior).trans (h i prior)
  have a := next (i-n) (by omega)
  rwa [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le (by omega : n ≤ i)] at a

def area (l : Layout) (v : Input) := Columns.area l v 6

def cell (l : Layout) (v : Input) (i : Nat) := slot (area l v) i

structure Stored (l : Layout) (v : Input) (p : Prefix) (a : Values) (i : Nat)
    (m : Arm64.Memory) : Prop where
  batch : Batch p a v
  bound : i ≤ v.commitments.size
  values : ∀ j (lt : j < p.keys.size), residue m (cell l v j).base =
    encodeValue ((prefixSum p a i)[j]'(lt.trans_eq (size p a i).symm))

theorem start {l : Layout} {v : Input} {p : Prefix} {a : Values} (b : Batch p a v)
    (zero : Zero m (area l v).base (32*p.keys.size)) : Stored l v p a 0 m := by
  refine ⟨b,Nat.zero_le _,?_⟩
  intro j lt
  have eq : ∀ h : j < (prefixSum p a 0).size, (prefixSum p a 0)[j] = (0 : Fr) := by
    rw [initial]
    intro h
    exact Array.getElem_replicate ..
  rw [eq]
  exact zero.scalar (i := 32 * j) (by omega)

#print axioms Zero.empty
#print axioms Zero.word
#print axioms Zero.scalar
#print axioms Zero.append
#print axioms start
end Crypto.Kzg.VerifyCellKzgProofBatch.Totals
