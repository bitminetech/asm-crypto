import Proofs.KzgVerifyImpl.Calls
import Proofs.BlsCoreVerifyPoint.Trail

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

set_option maxHeartbeats 450000

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsCoreVerifyPoint (setup_outside copy_access)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion copied_outside)
open Crypto.BlsFp2Mul (fieldRegion)
open Crypto.BlsPairingCheck (read_stored outside_store)
open Crypto.BlsG2Double (pointRegion)

variable {l : Layout} {k : Stack} {m n : Arm64.Memory} {xy one p : Word} {a : Input}

theorem twist_outside (m : Arm64.Memory) (xy one : Word)
    (v : (pointRegion p).Valid) (x : Word) (away : ¬(pointRegion p).Contains x) :
    (install m p xy one).cells x = m.cells x := by
  have front : (copiedRegion p 24).Valid := by
    simpa [regionSlice,pointRegion,copiedRegion] using
      regionSlice_valid _ 0 192 v (by change _ ≤ 288; decide)
  have sub : Within (copiedRegion p 24) (pointRegion p) := by
    simpa [regionSlice,pointRegion,copiedRegion] using
      (show Within (regionSlice (pointRegion p) 0 192) (pointRegion p) from
        regionSlice_inside _ 0 192 v (by change _ ≤ 288; decide))
  have real : (fieldRegion (p+192#64)).Valid :=
    regionSlice_valid _ 192 48 v (by change _ ≤ 288; decide)
  have imag : (fieldRegion (p+240#64)).Valid :=
    regionSlice_valid _ 240 48 v (by change _ ≤ 288; decide)
  let a := copyWords m p xy 24
  let b := copyWords a (p+192#64) one 6
  have last : (writeWords b (p+240#64) (fun _ => 0) 6).cells x = b.cells x :=
    Crypto.HMACSHA256.ARM64.writeWords_outside b (p+240#64) (fun _ => 0) 6 x
      (Crypto.ARM64.Imported.caller_outside_delta _ imag x
        (fun h => away (regionSlice_inside _ 240 48 v (by change _ ≤ 288; decide) x h)))
  have mid : b.cells x = a.cells x := copied_outside a (p+192#64) one 6 real x
    (fun h => away (regionSlice_inside _ 192 48 v (by change _ ≤ 288; decide) x h))
  have first := copied_outside m p xy 24 front x (fun h => away (sub x h))
  have eq : install m p xy one = writeWords b (p+240#64) (fun _ => 0) 6 := rfl
  exact (congrArg (fun u : Arm64.Memory => u.cells x) eq).trans (last.trans (mid.trans first))

theorem zeros_access (m : Arm64.Memory) (d : Word) (i : Nat) :
    Retained m (writeWords m d (fun _ => 0) i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact ih.trans (.store _ _ _)

theorem Space.putG1 (s : Space l k) (m : Arm64.Memory) (xy one : Word) :
    Update l k .p m (BlsSkToPk.install m l.p xy one) := by
  refine Update.store s ((copy_access m l.p xy 12).trans (copy_access _ (l.p+96#64) one 6)) ?_
  rw [l.at_slot]
  exact setup_outside (p := l.p) m xy one (s.layout.extent .p)

theorem Space.putG2 (s : Space l k) (m : Arm64.Memory) (xy one : Word)
    (b : Slot) (w : b.width = 288) :
    Update l k b m (install m (l.ptr b) xy one) := by
  refine Update.store s (((copy_access m (l.ptr b) xy 24).trans (copy_access _ (l.ptr b+192#64) one 6)).trans (zeros_access _ (l.ptr b+240#64) 6)) ?_
  have v := s.layout.extent b
  rw [l.at_slot,w]
  rw [w] at v
  exact twist_outside m xy one v

theorem Space.putCopy (s : Space l k) (m : Arm64.Memory) :
    Update l k .copy m (copyWords m l.copy l.proof 18) := by
  refine Update.store s (copy_access _ _ _ _) ?_
  rw [l.at_slot]
  exact copied_outside m l.copy l.proof 18 (s.layout.extent .copy)

theorem Space.putCount (s : Space l k) (m : Arm64.Memory) :
    Update l k .count m (m.write64 l.pairs 2#64) := by
  refine Update.store s (.store _ _ _) ?_
  rw [l.at_slot]
  exact outside_store _ _ (s.layout.extent .count)

structure UnitTable (l : Layout) (one : Word) : Prop where
  valid : (fieldRegion one).Valid
  separate : l.state.Disjoint (fieldRegion one)

theorem UnitTable.away (h : UnitTable l one) (v : l.Valid) (b : Slot) :
    (⟨l.ptr b,b.width⟩ : Region).Disjoint (fieldRegion one) := by
  rw [← l.at_slot]
  exact fun p t => h.separate p ⟨v.inside b p t.1,t.2⟩

theorem AfterCanonY.place (d : AfterCanonY l m a) (s : Space l k)
    (z : UnitTable l one) (lit : BlsSkToPk.Literals m xy one)
    (eq : n = BlsSkToPk.install m l.p xy one) : Trail l k m n ∧ AfterGenP l n a := by
  subst n
  have u := s.putG1 m xy one
  exact ⟨u.toTrail,d.advance s u (BlsSkToPk.installed (s.layout.extent .p) z.valid (z.away s.layout .p) lit)⟩

theorem AfterAddP.place (d : AfterAddP l m a) (s : Space l k)
    (z : UnitTable l one) (lit : Twist m xy one)
    (eq : n = install m l.h xy one) : Trail l k m n ∧ AfterGenH l n a := by
  subst n
  have u := s.putG2 m xy one .h rfl
  exact ⟨u.toTrail,d.advance s u (twist_installed (s.layout.extent .h) z.valid (z.away s.layout .h) lit)⟩

theorem AfterNegH.place (d : AfterNegH l m a) (s : Space l k)
    (eq : n = copyWords m l.copy l.proof 18) : Trail l k m n ∧ AfterCopy l n a := by
  subst n
  have u := s.putCopy m
  exact ⟨u.toTrail,d.advance s u ((BlsG1AddAffine.copied_point m l.copy l.proof).trans d.source.proof)⟩

theorem AfterCanonZ.place (d : AfterCanonZ l m a) (s : Space l k)
    (z : UnitTable l one) (lit : Twist m xy one)
    (eq : n = install m l.q xy one) : Trail l k m n ∧ AfterGenQ l n a := by
  subst n
  have u := s.putG2 m xy one .q rfl
  exact ⟨u.toTrail,d.advance s u (twist_installed (s.layout.extent .q) z.valid (z.away s.layout .q) lit)⟩

theorem AfterAddQ.place (d : AfterAddQ l m a) (s : Space l k)
    (eq : n = m.write64 l.pairs 2#64) : Trail l k m n ∧ AfterCount l n a := by
  subst n
  have u := s.putCount m
  exact ⟨u.toTrail,d.advance s u (read_stored _ _ _)⟩

#print axioms twist_outside
#print axioms zeros_access
#print axioms Space.putG1
#print axioms Space.putG2
#print axioms Space.putCopy
#print axioms Space.putCount
#print axioms UnitTable.away
#print axioms AfterCanonY.place
#print axioms AfterAddP.place
#print axioms AfterNegH.place
#print axioms AfterCanonZ.place
#print axioms AfterAddQ.place

end Crypto.Kzg.VerifyImpl
