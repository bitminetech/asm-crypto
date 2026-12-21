import Proofs.KzgRecoverCellsAndKzgProofs.ZeroBuffer
import Proofs.BlsG1Neg.CopyMemory

set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Transfer
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside read64_byte)
open Crypto.Kzg.BatchInverse (slot residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsG1Neg (copyRegion copiedMemory copied_words_memory)

structure Fits (src dst : Address) (n : Nat) : Prop where
  srcValid : (⟨src,n⟩ : Region).Valid
  dstValid : (⟨dst,n⟩ : Region).Valid
  separate : (⟨src,n⟩ : Region).Disjoint ⟨dst,n⟩
  limit : n < 2^64

structure Copied (src dst : Address) (n : Nat) (m t : Arm64.Memory) : Prop where
  outside : ∀ q, n ≤ (q - dst).toNat → t.cells q = m.cells q
  byte : ∀ i < n, t.read8 (dst + BitVec.ofNat 64 i) = m.read8 (src + BitVec.ofNat 64 i)

variable {p q : Address} {n : Nat} {m t : Arm64.Memory}

theorem Fits.apart (h : Fits p q n) (i : Nat) (lt : i < n) :
    n ≤ (p + BitVec.ofNat 64 i - q).toNat :=
  caller_outside_delta _ h.dstValid _ fun hit =>
    h.separate _ ⟨caller_region_contains_offset _ h.srcValid i lt,hit⟩

theorem Copied.frame (h : Copied p q n m t) (ok : Fits p q n)
    (x : Address) (miss : ¬(⟨q,n⟩ : Region).Contains x) : t.cells x = m.cells x :=
  h.outside x (caller_outside_delta _ ok.dstValid x miss)

theorem Copied.word (h : Copied p q n m t) (i : Nat) (hi : i + 8 ≤ n) :
    t.read64 (q + BitVec.ofNat 64 i) = m.read64 (p + BitVec.ofNat 64 i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let b : Fin 8 := ⟨j / 8,by omega⟩
  have octet := h.byte (i + b.val) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc,← read64_byte,← read64_byte] at octet
  have bit := congrArg (fun a : BitVec 8 => a.getLsbD (j % 8)) octet
  simp only [BitVec.getLsbD_extractLsb',Nat.mod_lt _ (by decide : 0 < 8),decide_true,
    Bool.true_and] at bit
  have pos : 8 * b.val + j % 8 = j := by dsimp [b]; omega
  rwa [pos] at bit

theorem Copied.scalar (h : Copied p q n m t) (i : Nat) (hi : 32 * i + 32 ≤ n) :
    residue t (q + BitVec.ofNat 64 (32 * i)) = residue m (p + BitVec.ofNat 64 (32 * i)) := by
  have eq (j : Nat) (hj : j ≤ 24) :
      t.read64 (q + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) =
      m.read64 (p + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.word _ (by omega)
  have a := eq 0 (by decide)
  have b := eq 8 (by decide)
  have c := eq 16 (by decide)
  have d := eq 24 (by decide)
  simp at a b c d
  simp only [residue,readLimbs,a,b,c,d]

theorem moved (h : Fits p q (8*n)) (m : Arm64.Memory) :
    Copied p q (8*n) m (copiedMemory n m p q) := by
  rw [copied_words_memory _ _ _ _ h.srcValid h.dstValid h.separate]
  refine ⟨fun _ away => writeWords_outside _ _ _ _ _ away,?_⟩
  intro i lt
  let k : Fin 8 := ⟨i%8,Nat.mod_lt _ (by decide)⟩
  have sum : 8 * (i/8) + k.val = i := by dsimp [k]; omega
  have byte := writeWords_byte m q
    (fun j => m.read64 (p + BitVec.ofNat 64 (8*j))) n (i/8) k (by omega) h.limit
  rw [read64_byte,BitVec.add_assoc,← BitVec.ofNat_add,sum,BitVec.add_assoc,← BitVec.ofNat_add,sum] at byte
  exact byte

#print axioms Fits.apart
#print axioms Copied.frame
#print axioms Copied.word
#print axioms Copied.scalar
#print axioms moved
end Crypto.Kzg.RecoverCellsAndKzgProofs.Transfer
