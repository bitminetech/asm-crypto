import Proofs.BlsPairingCheck.Comparison
import Proofs.BlsMillerLoop.SeedAccess

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMiller (Allows)
open Crypto.BlsMillerLoop (record Stack CopyAccess OneAccess)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside prefix_valid prefix_subset slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne initialized_value)
open Crypto.BlsFp12CyclotomicPow (oneValue montgomery_one)
open Crypto.BlsFp12Mul (values)

structure UnitPool (l : Layout) (s : Region) (m : Arm64.Memory) (a : Word) : Prop where
  valid : (copiedRegion a 6).Valid
  aligned : a.toNat % 8 = 0
  outside : ∀ p, (copiedRegion a 6).Contains p → ¬internal l s p
  value : (readWords m a).value = 2^384 % BlsFpNeg.modulus

variable {l : Layout} {s : Region} {st : Stack} {m n : Arm64.Memory} {a : Word} {rd wr : Word → Prop}

theorem UnitPool.keep (h : UnitPool l s m a) (k : Keeps l s m n) : UnitPool l s n a :=
  ⟨h.valid,h.aligned,h.outside,(congrArg BlsFpNeg.Words.value
    (BlsFp2Mul.read_field_agree a h.valid (fun p hit => k p (h.outside p hit)))).trans h.value⟩

theorem UnitPool.access (h : UnitPool l s m a) (v : Access l s rd wr)
    (read : Allows rd (copiedRegion a 6)) : OneAccess rd wr l.work a 66 := by
  have x : Window (copiedRegion l.work 6) l.scratch := by
    have w := v.frame.work_window.part 0 48 (by change _ ≤ 4608;decide) (by decide) (by decide)
    simpa [BlsFp12Conjugate.slice,Layout.scratch,copiedRegion] using w
  have y := v.frame.work_window.part 48 528 (by change _ ≤ 4608;decide) (by decide) (by decide)
  exact ⟨⟨x.valid,h.valid,fun p hit => h.outside p hit.2 (.inl (x.inside p hit.1)),read,
      fun p hit => v.writes p (.inr (.inl (x.inside p hit)))⟩,
    y.valid,fun p hit => v.writes p (.inr (.inl (y.inside p hit)))⟩

theorem UnitPool.seed (h : UnitPool l st.full m a) (v : Frame l st.full) (fits : st.fits)
    (eq : n = initializeOne m l.work a) :
    Impact l st m n ∧ values n l.work = oneValue := by
  subst n
  have outside (p : Word) (no : ¬(record l.work).Contains p) :
      (initializeOne m l.work a).cells p = m.cells p := by
    have zeros := slice_valid _ 48 528 v.acc (by change _ ≤ 576;decide) (by decide)
    have away := caller_outside_delta _ zeros p (fun hit => no
      (slice_inside _ 48 528 v.acc (by change _ ≤ 576;decide) (by decide) p hit))
    unfold initializeOne
    rw [writeWords_outside _ _ _ _ p away]
    exact copied_outside _ _ _ _ (prefix_valid (count := 72) (by decide : 6 ≤ 72) v.acc)
      p (fun hit => no (prefix_subset (count := 72) (by decide : 6 ≤ 72) hit))
  exact ⟨⟨fun p no => outside p (fun hit => no (.inl (l.acc_in p hit))),
    fun p hit => outside p (fun z => v.scratchStack p ⟨Stack.local_in fits p hit,l.acc_in p z⟩)⟩,
    (initialized_value m v.acc ((BlsFp6Mul.ARM64.packed_words m a).trans h.value)).trans montgomery_one⟩

#print axioms UnitPool.keep
#print axioms UnitPool.access
#print axioms UnitPool.seed

end Crypto.BlsPairingCheck
