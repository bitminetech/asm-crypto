import Proofs.KzgVerifyImpl.Stores
import Proofs.KzgFrNeg.ARM64Serial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.KzgFrNeg.ARM64 (nthWord)
open EthLib.Cryptography.Bls (Fr)

variable {m n : Arm64.Memory} {src dst : Word} {x : Fr}

theorem ScalarAt.range (h : ScalarAt m src x) : (readWords m src).value < KzgFrNeg.modulus := by
  rw [← Crypto.X25519.Add.ofLE_words,field_words]
  exact h.canonical

structure ScalarChange (m n : Arm64.Memory) (dst : Word) : Prop where
  access : Retained m n
  frame : ∀ p, ¬(⟨dst,32⟩ : Region).Contains p → n.cells p = m.cells p

theorem ScalarChange.write (w : Nat → Word) (m : Arm64.Memory) (v : (⟨dst,32⟩ : Region).Valid) :
    ScalarChange m (writeWords m dst w 4) dst :=
  ⟨⟨funext (Crypto.HMACSHA256.ARM64.writeWords_perm _ _ _ _),
    Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _⟩,
   fun p h => writeWords_outside _ _ _ _ p (caller_outside_delta _ v p h)⟩

theorem ScalarChange.update {l : Layout} {k : Stack} {a : Slot}
    (c : ScalarChange m n dst) (s : Space l k) (h : Within ⟨dst,32⟩ (l.slot a)) :
    Update l k a m n :=
  Update.store s c.access (fun p away => c.frame p (fun x => away (h p x)))

structure Negated (m n : Arm64.Memory) (src dst : Word) : Prop extends ScalarChange m n dst where
  value : KzgFrNeg.Result (readWords m src).bytes (readWords n dst).bytes

theorem Negated.of_write {w : KzgFrNeg.Words} (v : (⟨dst,32⟩ : Region).Valid)
    (out : n = writeWords m dst (nthWord w) 4)
    (spec : KzgFrNeg.Result (readWords m src).bytes w.bytes) : Negated m n src dst := by
  subst n
  refine ⟨.write _ _ v,?_⟩
  have read : readWords (writeWords m dst (nthWord w) 4) dst = w := by
    have word (i : Fin 4) := writeWords_word m dst (nthWord w) 4 i.val i.isLt (by decide)
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    cases w
    simp [readWords,nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0,h1,h2,h3⟩
  rw [read]
  exact spec

#print axioms ScalarAt.range
#print axioms ScalarChange.write
#print axioms ScalarChange.update
#print axioms Negated.of_write

end Crypto.Kzg.VerifyImpl
