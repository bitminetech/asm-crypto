import Proofs.BlsSign.Space
import Proofs.BlsG2Compress.OutputMemory
import Proofs.BlsHashToG2Point.PointMap

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsSign

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.BlsHashToG2Point (Footprint Retained savedAt XmdSpace)

variable {l : Layout} {top p code : Address} {depth saved child : Nat}
  {m n o : Arm64.Memory}

theorem Space.below (v : Space l top depth) (bound : saved + child ≤ depth)
    (hit : (stackRegion (savedAt top saved) child).Contains p) :
    (stackRegion top depth).Contains p := by
  rw [← XmdSpace.lower] at hit
  exact v.sub bound (regionSlice_inside _ _ _ (v.smaller bound)
    (by change 0 + child ≤ saved + child;omega) _ hit)

theorem Space.slots (v : Space l top depth) (bound : saved + child ≤ depth) :
    (stackRegion top saved).Disjoint (stackRegion (savedAt top saved) child) := by
  change (⟨savedAt top saved,saved⟩ : Region).Disjoint _
  rw [← XmdSpace.upper top saved child,← XmdSpace.lower]
  intro q h
  exact regionSlices_disjoint _ 0 child child saved (v.smaller bound) (by omega)
    (by change child+saved ≤ saved+child;omega) q ⟨h.2,h.1⟩

/-- The hash stage writes to the workspace body and child stack. Its point
    is an internal scratch slot and cannot reach the caller's output. -/
structure Hashed (l : Layout) (top : Address) (depth : Nat) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  frame : ∀ p, ¬l.work.Contains p → ¬(stackRegion top depth).Contains p → n.cells p = m.cells p

theorem Hashed.from_worker {i : BlsHashToG2Point.Phase} (v : l.Valid) (fits : l.fits)
    (h : Footprint l.child top depth m n i) : Hashed l top depth m n := by
  refine ⟨h.access,fun q w st => h.frame q (fun hit => w (v.workspace_inside fits q hit)) st ?_⟩
  exact fun _ hit => w (v.temp_inside fits q hit)

theorem Hashed.keep (v : Space l top depth) (bound : saved + child ≤ depth)
    (h : Hashed l (savedAt top saved) child m n) : Same m n (stackRegion top saved) := by
  intro q hit
  exact h.frame q (fun w => v.scratch q ⟨v.sub (by omega : saved ≤ depth) hit,v.valid.inside q w⟩)
    (fun t => v.slots bound q ⟨hit,t⟩)

theorem Hashed.compose (v : Space l top depth) (bound : saved + child ≤ depth)
    (f : Frame top depth m n) (h : Hashed l (savedAt top saved) child n o) :
    Hashed l top depth m o := by
  refine ⟨f.access.trans h.access,?_⟩
  exact fun q w st => (h.frame q w (fun hit => st (v.below bound hit))).trans (f.outside q st)

theorem Hashed.unchanged (v : Space l top depth) (h : Hashed l top depth m n) :
    Same m n l.out :=
  fun q hit => h.frame q (fun w => v.valid.separate q ⟨v.valid.inside q w,hit⟩)
    (fun k => v.output q ⟨k,hit⟩)


open Crypto.BlsSecretKey (KeyBytes)
open Crypto.BlsG2Compress (outputBytes)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {key scalar : KeyBytes}

structure Answer (l : Layout) (key : KeyBytes) (top : Address) (depth : Nat) (m n : Arm64.Memory)
    (code : Address) : Prop where
  status : code = Crypto.BlsSign.status key l.msg l.scratch.bytes
  value : code = 0#64 → reference key l.msg = .ok (packBytes (outputBytes n l.output))
  failure : code ≠ 0#64 → Same m n l.out
  early : code = 1#64 ∨ code = 4#64 → Same m n l.scratch
  access : Retained m n
  frame : ∀ q, ¬l.work.Contains q → ¬l.out.Contains q → ¬(stackRegion top depth).Contains q →
    n.cells q = m.cells q

theorem Answer.header (v : Space l top depth) (r : Answer l key top depth m n code) :
    n.read64 l.scratch.base = m.read64 l.scratch.base := by
  have h : Same m n (⟨l.scratch.base,8⟩ : Region) := by
    intro q hit
    have inside : l.scratch.Contains q := by
      have size := v.valid.header
      change l.scratch.base.toNat ≤ q.toNat ∧ q.toNat < l.scratch.base.toNat + 8 at hit
      unfold Region.Contains
      omega
    exact r.frame q (fun w => v.valid.header_away q ⟨hit,w⟩)
      (fun o => v.valid.separate q ⟨inside,o⟩) (fun k => v.scratch q ⟨k,inside⟩)
  have valid : (⟨l.scratch.base,8⟩ : Region).Valid := by
    have size := v.valid.header
    have z := v.valid.scratch
    unfold Region.Valid at *
    dsimp
    omega
  simpa [BlsXmd.ARM64.addr] using h.word valid 0 (by change 0+8 ≤ 8;decide)


theorem Answer.early_exit (v : Space l top depth) (f : Frame top depth m n)
    (neq : code ≠ 0#64) (correct : code = Crypto.BlsSign.status key l.msg l.scratch.bytes) :
    Answer l key top depth m n code := by
  refine ⟨correct,fun e => absurd e neq,?_,?_,f.access,fun q _ _ => f.outside q⟩
  · exact fun _ q hit => f.outside q (fun k => v.output q ⟨k,hit⟩)
  · exact fun _ q hit => f.outside q (fun k => v.scratch q ⟨k,hit⟩)

theorem Answer.invalid_key (v : Space l top depth) (f : Frame top depth m n)
    (bad : BlsSecretKey.reference key = none) : Answer l key top depth m n 4#64 :=
  early_exit v f (by decide) (invalid bad).symm

theorem Answer.insufficient (v : Space l top depth) (f : Frame top depth m n)
    (h : BlsSecretKey.reference key = some scalar) (small : ¬l.fits) :
    Answer l key top depth m n 1#64 :=
  early_exit v f (by decide) (short h (Nat.lt_of_not_ge small)).symm

theorem Answer.worker_failure (v : Space l top depth) (fits : l.fits)
    (accepted : BlsSecretKey.reference key = some scalar)
    (h : Hashed l top depth m n) (r : BlsHashToG2Point.Answer l.child n code) (bad : code ≠ 0#64) :
    Answer l key top depth m n code := by
  have eq : code = BlsHashToG2Point.status l.msg DST := r.1
  refine ⟨eq.trans (adequate accepted fits).symm,fun e => absurd e bad,
    fun _ => h.unchanged v,?_,h.access,fun q w _ => h.frame q w⟩
  unfold BlsHashToG2Point.status at eq
  split at eq <;> rw [eq] <;> intro hbad <;> rcases hbad with hbad | hbad <;> contradiction

theorem Answer.completed {u : Arm64.Memory}
    (fits : l.fits) (accepted : BlsSecretKey.reference key = some scalar)
    (hashed : BlsHashToG2Point.Answer l.child n 0#64)
    (product : BlsG2Mul.Holds o l.product (BlsG2Mul.reference (EthLib.Base.ByteOrder.ofLE scalar)
      (BlsG2Double.decode (readPoint n l.temp))))
    (encoded : outputBytes u l.output = BlsG2Compress.reference (readPoint o l.product))
    (access : Retained m u)
    (frame : ∀ q, ¬l.work.Contains q → ¬l.out.Contains q → ¬(stackRegion top depth).Contains q →
      u.cells q = m.cells q) : Answer l key top depth m u 0#64 := by
  have status : 0#64 = BlsHashToG2Point.status l.msg DST := hashed.1
  refine ⟨status.trans (adequate accepted fits).symm,?_,fun e => absurd rfl e,
    fun e => absurd e (by decide),access,frame⟩
  intro _
  rw [encoded,BlsG2Compress.reference,BlsHashToG2.decode_eq,product.decode_eq]
  exact export_ok accepted (hashed.2 rfl).1

#print axioms Space.below
#print axioms Space.slots
#print axioms Hashed.from_worker
#print axioms Hashed.keep
#print axioms Hashed.compose
#print axioms Hashed.unchanged
#print axioms Answer.header
#print axioms Answer.early_exit
#print axioms Answer.invalid_key
#print axioms Answer.insufficient
#print axioms Answer.worker_failure
#print axioms Answer.completed

end Crypto.BlsSign
