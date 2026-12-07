import Proofs.BlsPsi.SelectionValue
import Proofs.BlsPsi.ARMCoordinateValue

namespace Crypto.BlsPsi

open Crypto.Baseline
open Crypto.BlsPsi2 (stateArea readCoordinate coordinateArea coordinate_valid coordinate_disjoint montgomeryOne)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords fieldRegion)
open Crypto.BlsFp2Mul (read_field_agree read_field_written)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

def normalizedMemory (m : Arm64.Memory) (candidate one : Address) : Arm64.Memory :=
  writeWords (BlsFp12Conjugate.copyWords m (candidate+192#64) one 6)
    (candidate+240#64) (fun _ => 0#64) 6

private theorem low_field (p : Address) : fieldRegion (p+192#64) = regionSlice (stateArea p) 192 48 := rfl
private theorem high_field (p : Address) : fieldRegion (p+240#64) = regionSlice (stateArea p) 240 48 := rfl

theorem normalized_outside {m : Arm64.Memory} {p one : Address} (valid : (stateArea p).Valid)
    (a : Address) (outside : ¬(coordinateArea p 2).Contains a) :
    (normalizedMemory m p one).cells a = m.cells a := by
  have z := coordinate_valid valid 2
  have lo : fieldRegion (p+192#64) = regionSlice (coordinateArea p 2) 0 48 := by
    change (⟨p+192#64,48⟩ : Region) = ⟨p+192#64+0#64,48⟩
    rw [BitVec.add_zero]
  have hi : fieldRegion (p+240#64) = regionSlice (coordinateArea p 2) 48 48 := by
    change (⟨p+240#64,48⟩ : Region) = ⟨p+192#64+48#64,48⟩
    rw [BitVec.add_assoc]; rfl
  have lowValid := regionSlice_valid _ _ _ valid (show 192+48 ≤ 288 by decide)
  have highValid := regionSlice_valid _ _ _ valid (show 240+48 ≤ 288 by decide)
  have noLow := caller_outside_delta (fieldRegion (p+192#64)) ((low_field p).symm ▸ lowValid) a
    (fun h => outside (regionSlice_inside _ _ _ z (by change 0+48 ≤ 96; decide) a (lo ▸ h)))
  have noHigh := caller_outside_delta (fieldRegion (p+240#64)) ((high_field p).symm ▸ highValid) a
    (fun h => outside (regionSlice_inside _ _ _ z (by change 48+48 ≤ 96; decide) a (hi ▸ h)))
  unfold normalizedMemory
  exact (writeWords_outside _ _ _ _ _ noHigh).trans (writeWords_outside _ _ _ _ _ noLow)

theorem normalized_axis {m : Arm64.Memory} {p one : Address} (valid : (stateArea p).Valid)
    (i : Fin 3) (xy : i ≠ 2) :
    readCoordinate (normalizedMemory m p one) (coordinateArea p i).base =
      readCoordinate m (coordinateArea p i).base := by
  exact coordinate_agree (coordinate_valid valid i)
    (fun a inside => normalized_outside valid a (fun z => coordinate_disjoint valid xy a ⟨inside,z⟩))

theorem normalized_z {m : Arm64.Memory} {p one : Address} (valid : (stateArea p).Valid)
    (value : (readWords m one).value = montgomeryOne) :
    readCoordinate (normalizedMemory m p one) (coordinateArea p 2).base = (montgomeryOne,0) := by
  unfold normalizedMemory
  rw [ARM64.copy_fields]
  let mid := BlsFpNeg.ARM64.writeWords m (p+192#64) (readWords m one)
  let out := writeWords mid (p+240#64) (fun _ => 0#64) 6
  have lowValid : (fieldRegion (p+192#64)).Valid :=
    regionSlice_valid _ _ _ valid (by change 192+48 ≤ 288; decide)
  have highValid : (fieldRegion (p+240#64)).Valid :=
    regionSlice_valid _ _ _ valid (by change 240+48 ≤ 288; decide)
  have apart : (fieldRegion (p+192#64)).Disjoint (fieldRegion (p+240#64)) :=
    regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change 240+48 ≤ 288; decide)
  have same : readWords out (p+192#64) = readWords mid (p+192#64) := by
    apply read_field_agree _ lowValid
    intro a h
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ highValid a (fun b => apart a ⟨h,b⟩))
  have upper : readWords out (p+240#64) = ⟨0,0,0,0,0,0⟩ :=
    read_field_written mid (p+240#64) ⟨0,0,0,0,0,0⟩
  change ((readWords out (p+192#64)).value,(readWords out (p+192#64+48#64)).value) = _
  rw [BitVec.add_assoc,show 192#64+48#64 = 240#64 from rfl,same,show readWords mid (p+192#64) = _ from
    read_field_written _ _ _,upper,value]
  rfl

end Crypto.BlsPsi
