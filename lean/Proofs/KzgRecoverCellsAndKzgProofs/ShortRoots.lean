import Proofs.KzgRecoverCellsAndKzgProofs.GapMemory
import Proofs.KzgBitReversal.IndexWords
import Proofs.KzgBitReversal.ReverseWords

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Short
open Crypto.KzgBitReversal (Index reversed reverse_word reversed_eq_ethlib reverseWordLoop
  reverse_word_loop reverseLoop_reference)
open Crypto.Kzg.RootsOfUnity (upstream_roots)
open private array_power_at from Proofs.KzgRootsOfUnity.Reference
open Crypto.Kzg.Fft (cells)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Kzg.BitReversal (reverseBits reverseBits_lt)
open EthLib.Cryptography.Kzg (computeRootsOfUnity)
open EthLib.Cryptography.Bls (Fr)
open Pipeline (absent)
open Arena (area Reduced)

def reverse (i : Nat) := reverseBits i 128

theorem bound (i : Nat) : reverse i < 128 := reverseBits_lt _ (by decide)

theorem arm {i : Nat} (lt : i < 128) :
    (BitVec.ofNat 64 i).reverse >>> 57 = BitVec.ofNat 64 (reverse i) := by
  have h := reverse_word 7 (by decide) ⟨i,lt⟩
  rw [reversed_eq_ethlib] at h
  exact h

theorem loop {i : Nat} (lt : i < 128) :
    reverseWordLoop 7 (BitVec.ofNat 64 i) 0 = BitVec.ofNat 64 (reverse i) := by
  have h := reverse_word_loop 7 i 0 (by omega)
  rw [reverseLoop_reference 7 ⟨i,lt⟩,reversed_eq_ethlib] at h
  exact h

variable {l : Layout} {v : Input} {m : Arm64.Memory} {i : Nat}

theorem entry (h : Reduced l v m) (i : Nat) :
    cells (area l v .reduced) m (reverse i) = encodeValue (Vanishing.root i) := by
  have e : Vanishing.root i = Fr.powNat (RootsOfUnity.root 128) (reverse i) := by
    unfold Vanishing.root
    simp only [upstream_roots]
    exact array_power_at _ 128 ⟨_,bound i⟩
  rw [e]
  exact h (reverse i) (bound i)

theorem absent_size (r : Ready v) : (absent v).size ≤ 64 :=
  valid_missing _ r.lo r.valid r.ordered

private theorem filtered {n : Nat} {f : Nat → Bool}
    (lt : i < ((Array.range n).filter f).size) : ((Array.range n).filter f)[i] < n := by
  have hit := Array.getElem_mem lt
  exact Array.mem_range.mp (Array.mem_filter.mp hit).1

theorem absent_lt (lt : i < (absent v).size) : (absent v)[i] < 128 := by
  unfold absent missing at lt ⊢
  exact filtered lt

def roots (v : Input) := (absent v).map Vanishing.root
def polynomial (v : Input) (i : Nat) := Vanishing.short (roots v) i

theorem size (lt : i ≤ (absent v).size) : (polynomial v i).size = i+1 :=
  Vanishing.length (by simpa [roots] using lt)

theorem start (v : Input) : polynomial v 0 = #[Fr.one] := Vanishing.start _

theorem step (lt : i < (absent v).size) :
    polynomial v (i+1) = Factor.product (polynomial v i) (Vanishing.root (absent v)[i]) := by
  unfold polynomial
  rw [Vanishing.push (by simpa [roots] using lt)]
  simp only [roots,Array.getElem_map]

#print axioms bound
#print axioms arm
#print axioms loop
#print axioms entry
#print axioms absent_size
#print axioms absent_lt
#print axioms size
#print axioms start
#print axioms step
end Crypto.Kzg.RecoverCellsAndKzgProofs.Short
