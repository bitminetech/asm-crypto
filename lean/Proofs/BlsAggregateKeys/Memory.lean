import Proofs.BlsAggregateKeys.Agreement
import Proofs.BlsG1AddAffine.CopyValues
import Proofs.BlsG1AddAffine.ARMZeroOutput
import Proofs.BlsG1Mul.InfinityCoordinates

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace Crypto.BlsAggregateKeys

open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_valid copiedRegion copyWords copied_outside)
open Crypto.BlsFp2Mul (fieldValue fieldRegion read_field_agree)
open Crypto.BlsG1AddAffine (copied_field field_outside_slice)
open Crypto.BlsG1AddAffine.ARM64 (zero_field)
open Crypto.BlsG1Double (pointValue pointRegion coordinates)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open EthLib.Cryptography.Bls (Fp G1)

def literal (m : Arm64.Memory) (one : Word) :=
  fieldValue m one = 2^384 % Crypto.BlsFpNeg.modulus

def install (m : Arm64.Memory) (p one : Word) : Arm64.Memory :=
  writeWords (copyWords (copyWords m p one 6) (p + 48#64) one 6) (p + 96#64) (fun _ => 0) 6

theorem copy_field (m : Arm64.Memory) (p one : Word) :
    fieldValue (copyWords m p one 6) p = fieldValue m one := by
  simpa using copied_field m p one 6 0 (by decide) (by decide)

theorem installed {m : Arm64.Memory} {p one : Word}
    (v : (pointRegion p).Valid) (ov : (fieldRegion one).Valid)
    (sep : (pointRegion p).Disjoint (fieldRegion one)) (lit : literal m one) :
    pointValue (install m p one) p = coordinates (G1.zero : G1 Fp) := by
  let x := copyWords m p one 6
  let y := copyWords x (p+48#64) one 6
  have xv : (copiedRegion p 6).Valid := by
    have h := slice_valid _ 0 48 v (by change _ ≤ 144; decide) (by decide)
    simpa [copiedRegion,slice,pointRegion] using h
  have yv : (copiedRegion (p+48#64) 6).Valid :=
    slice_valid _ 48 48 v (by change _ ≤ 144; decide) (by decide)
  have zv : (copiedRegion (p+96#64) 6).Valid :=
    slice_valid _ 96 48 v (by change _ ≤ 144; decide) (by decide)
  have source : fieldValue x one = fieldValue m one := by
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ ov
    intro a hit
    apply copied_outside _ _ _ _ xv
    exact fun inside => sep a ⟨Crypto.BlsFp12Conjugate.prefix_subset
      (by decide : 6 ≤ 18) inside,hit⟩
  have xKept : fieldValue y p = fieldValue x p := by
    simpa using field_outside_slice (m := x) (out := y) v 0 1 (by decide)
      (copied_outside x (p+48#64) one 6 yv)
  have outside (a : Word) (h : ¬(copiedRegion (p+96#64) 6).Contains a) :
      (install m p one).cells a = y.cells a :=
    writeWords_outside y (p+96#64) (fun _ => 0) 6 a (caller_outside_delta _ zv _ h)
  have a : fieldValue (install m p one) p = fieldValue y p := by
    simpa using field_outside_slice (m := y) (out := install m p one) v 0 2 (by decide) outside
  have b : fieldValue (install m p one) (p+48#64) = fieldValue y (p+48#64) :=
    field_outside_slice (m := y) (out := install m p one) v 1 2 (by decide) outside
  have c : fieldValue (install m p one) (p+96#64) = 0 := zero_field y _
  rw [Crypto.BlsG1Mul.infinity_coordinates]
  exact Prod.ext (a.trans (xKept.trans ((copy_field m p one).trans lit)))
    (Prod.ext (b.trans ((copy_field x _ _).trans (source.trans lit))) c)

end Crypto.BlsAggregateKeys
