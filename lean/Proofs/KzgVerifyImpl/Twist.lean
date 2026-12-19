import Proofs.KzgVerifyImpl.Packet
import Proofs.BlsSkToPk.Memory
import Proofs.BlsG1AddAffine.ARMZeroOutput

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open EthLib.Cryptography.Bls (G2)
open Crypto.BlsFp6Mul (fromFp fromFp2)
open Crypto.BlsFp2Mul (fieldValue fieldRegion)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG2Double (pointRegion pointValue coordinates)
open Crypto.BlsFp12Conjugate (copyWords copied_outside copiedRegion words_agree)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.HMACSHA256 (regionSlice_valid regionSlices_disjoint regionSlice_inside)
open Crypto.BlsG1AddAffine (copied_field)
open Crypto.BlsG1AddAffine.ARM64 (zero_field)
open Crypto.ARM64.Imported (caller_outside_delta)

structure Twist (m : Arm64.Memory) (xy one : Word) : Prop where
  x : (readFp2 m xy).values = fromFp2 G2.generator.x
  y : (readFp2 m (xy+96#64)).values = fromFp2 G2.generator.y
  one : fieldValue m one = fromFp G2.generator.z.c0

def install (m : Arm64.Memory) (p xy one : Word) :=
  writeWords (copyWords (copyWords m p xy 24) (p+192#64) one 6) (p+240#64) (fun _ => 0) 6

variable {m : Arm64.Memory} {p xy one : Word}

theorem keep_leading (u w : Arm64.Memory) (v : (pointRegion p).Valid) (i d : Nat)
    (hi : i+48 ≤ d) (hd : d+48 ≤ 288)
    (f : ∀ x, ¬(fieldRegion (p + BitVec.ofNat 64 d)).Contains x → w.cells x = u.cells x) :
    fieldValue w (p+BitVec.ofNat 64 i) = fieldValue u (p+BitVec.ofNat 64 i) := by
  apply congrArg Crypto.BlsFpNeg.Words.value
  apply words_agree _ _ (regionSlice_valid _ i 48 v (by change _ ≤ 288; omega))
  intro x hx
  have outside := regionSlices_disjoint _ i 48 d 48 v hi hd
  exact f x (fun hit => outside x ⟨hx,hit⟩)

theorem zeros_outside (u : Arm64.Memory) (v : (fieldRegion p).Valid)
    (x : Word) (d : ¬(fieldRegion p).Contains x) :
    (writeWords u p (fun _ => 0#64) 6).cells x = u.cells x :=
  writeWords_outside u p (fun _ => 0#64) 6 x (caller_outside_delta _ v x d)

theorem twist_installed (v : (pointRegion p).Valid) (zv : (fieldRegion one).Valid)
    (sep : (pointRegion p).Disjoint (fieldRegion one)) (lit : Twist m xy one) :
    BlsG2Mul.Holds (install m p xy one) p G2.generator := by
  let a := copyWords m p xy 24
  let b := copyWords a (p+192#64) one 6
  let c := writeWords b (p+240#64) (fun _ => 0#64) 6
  have front : (copiedRegion p 24).Valid := by
    simpa [Crypto.HMACSHA256.regionSlice,pointRegion,copiedRegion] using
      regionSlice_valid _ 0 192 v (by change _ ≤ 288; decide)
  have real : (fieldRegion (p+192#64)).Valid :=
    regionSlice_valid _ 192 48 v (by change _ ≤ 288; decide)
  have imag : (fieldRegion (p+240#64)).Valid :=
    regionSlice_valid _ 240 48 v (by change _ ≤ 288; decide)
  have source : fieldValue a one = fieldValue m one := by
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply words_agree _ _ zv
    intro x hx
    apply copied_outside _ _ _ _ front
    intro hit
    have sub := regionSlice_inside _ 0 192 v (by change _ ≤ 288; decide)
    simp only [Crypto.HMACSHA256.regionSlice,pointRegion,BitVec.add_zero] at sub
    exact sep x ⟨sub x hit,hx⟩
  have last (i : Nat) (hi : i+48 ≤ 240) :
      fieldValue c (p+BitVec.ofNat 64 i) = fieldValue b (p+BitVec.ofNat 64 i) :=
    keep_leading b c v i 240 hi (by decide) (zeros_outside b imag)
  have prev (i : Nat) (hi : i+48 ≤ 192) :
      fieldValue c (p+BitVec.ofNat 64 i) = fieldValue a (p+BitVec.ofNat 64 i) :=
    (last i (by omega)).trans (keep_leading a b v i 192 hi (by decide)
      (copied_outside a (p+192#64) one 6 real))
  have copied (i : Nat) (hi : i < 4) :
      fieldValue c (p+BitVec.ofNat 64 (48 * i)) = fieldValue m (xy+BitVec.ofNat 64 (48 * i)) :=
    (prev (48 * i) (by omega)).trans (copied_field m p xy 24 i (by omega) (by decide))
  have x : (readFp2 c p).values = (readFp2 m xy).values := by
    have h : fieldValue c (p+0#64) = fieldValue m (xy+0#64) := copied 0 (by decide)
    rw [BitVec.add_zero,BitVec.add_zero] at h
    exact Prod.ext h (copied 1 (by decide))
  have y : (readFp2 c (p+96#64)).values = (readFp2 m (xy+96#64)).values := by
    refine Prod.ext (copied 2 (by decide)) ?_
    change fieldValue c (p+96#64+48#64) = fieldValue m (xy+96#64+48#64)
    rw [BitVec.add_assoc,BitVec.add_assoc]
    exact copied 3 (by decide)
  have r : fieldValue c (p+192#64) = fromFp G2.generator.z.c0 := by
    refine (last 192 (by decide)).trans (Eq.trans ?_ (source.trans lit.one))
    simpa [b] using copied_field a (p+192#64) one 6 0 (by decide) (by decide)
  change pointValue c p = coordinates G2.generator
  rw [pointValue,coordinates,x,y,lit.x,lit.y]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext r ?_))
  change fieldValue c (p+192#64+48#64) = 0
  rw [BitVec.add_assoc]
  exact zero_field b (p+240#64)

#print axioms keep_leading
#print axioms zeros_outside
#print axioms twist_installed

end Crypto.Kzg.VerifyImpl
