import Proofs.BlsG2Compress.OutputMemory
import Proofs.BlsFp12Conjugate.CopyMemory

namespace Crypto.BlsG2Uncompress

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Base.ByteOrder (toLE)

inductive ZeroSite where
  | infinityX | infinityYZ | finiteZ

def ZeroSite.pairs : ZeroSite → Nat
  | .infinityX | .finiteZ => 3
  | .infinityYZ => 9

def ZeroSite.offset : ZeroSite → Nat
  | .infinityX => 48
  | .infinityYZ => 144
  | .finiteZ => 240

def ZeroSite.dest (site : ZeroSite) (output stack : BitVec 64) : BitVec 64 :=
  (match site with | .finiteZ => stack | _ => output) + BitVec.ofNat 64 site.offset

def ZeroSite.words (site : ZeroSite) := 2 * site.pairs

theorem words_range (site : ZeroSite) : site.words = 6 ∨ site.words = 18 := by
  cases site <;> decide +kernel

set_option maxHeartbeats 1800000 in
theorem zero_field (site : ZeroSite) (m : Arm64.Memory) (pos : BitVec 64) (i : Nat)
    (fits : i + 6 ≤ site.words) :
    (readWords (writeWords m pos (fun _ => 0#64) site.words)
      (pos + BitVec.ofNat 64 (8 * i))).bytes = toLE 48 0 := by
  have bound := words_range site
  have word (j : Nat) (small : j < 6) :
      (writeWords m pos (fun _ => 0#64) site.words).read64
        (pos + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * j)) = 0#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    exact writeWords_word m pos (fun _ => 0#64) site.words (i + j) (by omega) (by omega)
  generalize writeWords m pos (fun _ => 0#64) site.words = out at word ⊢
  generalize pos + BitVec.ofNat 64 (8 * i) = p at word ⊢
  have h0 : out.read64 p = 0#64 := by simpa using word 0 (by decide)
  have h1 : out.read64 (p + 8#64) = 0#64 := word 1 (by decide)
  have h2 : out.read64 (p + 16#64) = 0#64 := word 2 (by decide)
  have h3 : out.read64 (p + 24#64) = 0#64 := word 3 (by decide)
  have h4 : out.read64 (p + 32#64) = 0#64 := word 4 (by decide)
  have h5 : out.read64 (p + 40#64) = 0#64 := word 5 (by decide)
  change (Crypto.BlsFpNeg.Words.mk (out.read64 p) (out.read64 (p + 8#64)) (out.read64 (p + 16#64))
    (out.read64 (p + 24#64)) (out.read64 (p + 32#64)) (out.read64 (p + 40#64))).bytes = _
  rw [h0, h1, h2, h3, h4, h5]
  decide +kernel

#print axioms words_range
#print axioms zero_field

end Crypto.BlsG2Uncompress
