import Proofs.BlsSkToPk.Agreement
import Proofs.BlsG1AddAffine.CopyValues
import Proofs.BlsG1Mul.Representation

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace Crypto.BlsSkToPk

open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_valid copiedRegion copyWords copied_outside)
open Crypto.BlsFp2Mul (fieldValue fieldRegion read_field_agree)
open Crypto.BlsG1AddAffine (copied_field field_outside_slice)
open Crypto.BlsG1Double (readPoint pointValue point_value pointRegion coordinates decode)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp G1)

structure Literals (m : Arm64.Memory) (xy one : Word) : Prop where
  x : fieldValue m xy = fromFp generator.x
  y : fieldValue m (xy + 48#64) = fromFp generator.y
  z : fieldValue m one = fromFp generator.z

def install (m : Arm64.Memory) (p xy one : Word) : Arm64.Memory :=
  copyWords (copyWords m p xy 12) (p + 96#64) one 6

theorem installed {m : Arm64.Memory} {p xy one : Word}
    (v : (pointRegion p).Valid) (zv : (fieldRegion one).Valid)
    (sep : (pointRegion p).Disjoint (fieldRegion one)) (lit : Literals m xy one) :
    pointValue (install m p xy one) p = coordinates generator := by
  let mid := copyWords m p xy 12
  have front : (copiedRegion p 12).Valid := by
    have h := slice_valid _ 0 96 v (by change _ ≤ 144; decide) (by decide)
    simpa [copiedRegion, slice, pointRegion] using h
  have back : (copiedRegion (p + 96#64) 6).Valid :=
    slice_valid _ 96 48 v (by change _ ≤ 144; decide) (by decide)
  have z : fieldValue mid one = fieldValue m one := by
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ zv
    intro a ha
    apply copied_outside _ _ _ _ front
    intro hit
    apply sep a
    refine ⟨⟨hit.1,?_⟩,ha⟩
    change a.toNat < p.toNat + 144
    change _ ∧ a.toNat < p.toNat + 96 at hit
    omega
  have keeps (i : Fin 3) (ne : i ≠ 2) := field_outside_slice (m := mid)
    (out := install m p xy one) v i 2 ne (copied_outside mid _ one _ back)
  have hx : fieldValue (install m p xy one) p = fieldValue mid p := by simpa using keeps 0 (by decide)
  have hy : fieldValue (install m p xy one) (p + 48#64) = fieldValue mid (p + 48#64) := keeps 1 (by decide)
  have a : fieldValue mid p = fieldValue m xy := by
    simpa [mid] using copied_field m p xy 12 0 (by decide) (by decide)
  have b : fieldValue mid (p + 48#64) = fieldValue m (xy + 48#64) :=
    copied_field m p xy 12 1 (by decide) (by decide)
  have c : fieldValue (install m p xy one) (p + 96#64) = fieldValue mid one := by
    simpa [install,mid] using copied_field mid (p + 96#64) one 6 0 (by decide) (by decide)
  exact Prod.ext (hx.trans (a.trans lit.x))
    (Prod.ext (hy.trans (b.trans lit.y)) (c.trans (z.trans lit.z)))

end Crypto.BlsSkToPk
