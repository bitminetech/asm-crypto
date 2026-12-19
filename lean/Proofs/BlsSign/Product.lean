import Proofs.BlsSign.Decision
import Proofs.BlsHashToG2Point.Preserve

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsSign

open Crypto.Baseline (Address)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsHashToG2Point (Retained savedAt)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsSecretKey (KeyBytes)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE)

structure Factors (l : Layout) (key : KeyBytes) (ptr : Address) (m : Arm64.Memory) : Prop where
  hashed : BlsHashToG2Point.Answer l.child m 0#64
  scalar : ∃ k, BlsSecretKey.reference key = some k ∧ (readLimbs m ptr).value = ofLE k

def Product (l : Layout) (key : KeyBytes) (n : Arm64.Memory) :=
  ∃ k m, BlsSecretKey.reference key = some k ∧ BlsHashToG2Point.Answer l.child m 0#64 ∧
    BlsG2Mul.Holds n l.product (BlsG2Mul.reference (ofLE k) (BlsG2Double.decode (readPoint m l.temp)))

variable {l : Layout} {key : KeyBytes} {top ptr : Address} {depth child saved : Nat}
  {m n o : Arm64.Memory}

theorem Factors.canonical (h : Factors l key ptr m) : BlsG2Mul.Canonical m l.temp :=
  (h.hashed.2 rfl).2

theorem Factors.keep (v : Space l top depth) (fits : l.fits) (lo : 32 ≤ saved) (hi : saved ≤ depth)
    (h : Factors l key (savedAt top saved) m)
    (work : Same m n l.work) (stack : Same m n (stackRegion top saved)) :
    Factors l key (savedAt top saved) n := by
  obtain ⟨k,a,b⟩ := h.scalar
  refine ⟨h.hashed.preserve (v.valid.child fits) (work.sub (v.valid.temp_inside fits)),k,a,?_⟩
  rw [scalar_kept v lo hi stack,b]

theorem Factors.multiply (h : Factors l key ptr m) (mul : BlsG2Mul.Holds n l.product
    (BlsG2Mul.reference (readLimbs m ptr).value (BlsG2Double.decode (readPoint m l.temp)))) :
    Product l key n := by
  obtain ⟨k,a,b⟩ := h.scalar
  rw [b] at mul
  exact ⟨k,m,a,h.hashed,mul⟩

theorem Product.canonical (h : Product l key n) : BlsG2Mul.Canonical n l.product := by
  obtain ⟨_,_,_,_,p⟩ := h
  exact p.canonical

theorem Product.keep (v : l.Valid) (fits : l.fits) (h : Product l key n) (work : Same n o l.work) :
    Product l key o := by
  obtain ⟨k,s,a,b,p⟩ := h
  exact ⟨k,s,a,b,p.preserve (v.product fits) (work.sub (v.product_inside fits))⟩

theorem Hashed.then_mul (v : Space l top depth) (fits : l.fits) (bound : saved+child ≤ depth)
    (h : Hashed l top depth m n) (access : Retained n o)
    (frame : ∀ p, ¬(pointRegion l.product).Contains p →
      ¬(stackRegion (savedAt top saved) child).Contains p → o.cells p = n.cells p) :
    Hashed l top depth m o ∧ Same n o (stackRegion top saved) := by
  have childWrites : Hashed l (savedAt top saved) child n o :=
    ⟨access,fun p away => frame p (fun hit => away (v.valid.product_inside fits p hit))⟩
  refine ⟨⟨h.access.trans access,?_⟩,childWrites.keep v bound⟩
  exact fun p z k => (childWrites.frame p z (fun hit => k (v.below bound hit))).trans (h.frame p z k)

#print axioms Factors.canonical
#print axioms Factors.keep
#print axioms Factors.multiply
#print axioms Product.canonical
#print axioms Product.keep
#print axioms Hashed.then_mul

end Crypto.BlsSign
