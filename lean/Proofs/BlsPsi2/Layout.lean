import Proofs.BlsPsi2.Arithmetic
import Proofs.HMACSHA256.RegionSlice
import Proofs.BlsFp6Neg.NestedMemory

namespace Crypto.BlsPsi2

open Crypto.Baseline
open Crypto.BlsG2Neg (Point)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp6Neg (readFp2 readFp6)

abbrev Address := BitVec 64

def stateArea (point : Address) : Region := ⟨point, 288⟩
def xyArea (work : Address) : Region := ⟨work, 192⟩

def coordinateArea (point : Address) (i : Fin 3) : Region :=
  regionSlice (stateArea point) (96*i.val) 96

def affineArea (work : Address) (i : Fin 2) : Region :=
  regionSlice (xyArea work) (96*i.val) 96

def temporary (point : Address) : Region := coordinateArea point 2

theorem coordinate_valid {point : Address} (valid : (stateArea point).Valid) (i : Fin 3) :
    (coordinateArea point i).Valid :=
  regionSlice_valid _ _ _ valid (by have := i.isLt; change 96*i.val+96 ≤ 288; omega)

theorem coordinate_inside {point : Address} (valid : (stateArea point).Valid) (i : Fin 3) (addr : Address) :
    (coordinateArea point i).Contains addr → (stateArea point).Contains addr :=
  regionSlice_inside _ _ _ valid (by have := i.isLt; change 96*i.val+96 ≤ 288; omega) addr

theorem affine_valid {work : Address} (valid : (xyArea work).Valid) (i : Fin 2) :
    (affineArea work i).Valid :=
  regionSlice_valid _ _ _ valid (by have := i.isLt; change 96*i.val+96 ≤ 192; omega)

theorem affine_inside {work : Address} (valid : (xyArea work).Valid) (i : Fin 2) (addr : Address) :
    (affineArea work i).Contains addr → (xyArea work).Contains addr :=
  regionSlice_inside _ _ _ valid (by have := i.isLt; change 96*i.val+96 ≤ 192; omega) addr

theorem coordinate_disjoint {point : Address} (valid : (stateArea point).Valid) {i j : Fin 3}
    (distinct : i ≠ j) : (coordinateArea point i).Disjoint (coordinateArea point j) := by
  have hi := i.isLt
  have hj := j.isLt
  have different : i.val ≠ j.val := fun same => distinct (Fin.eq_of_val_eq same)
  by_cases earlier : i.val < j.val
  · exact regionSlices_disjoint _ _ _ _ _ valid (by omega) (by change 96*j.val+96 ≤ 288; omega)
  · intro addr h
    exact regionSlices_disjoint (stateArea point) (96*j.val) 96 (96*i.val) 96 valid
      (by omega) (by change 96*i.val+96 ≤ 288; omega) addr h.symm

theorem temporary_disjoint {point : Address} (valid : (stateArea point).Valid) {i : Fin 3}
    (live : i.val < 2) : (temporary point).Disjoint (coordinateArea point i) :=
  coordinate_disjoint valid (fun h => by have different := congrArg Fin.val h; omega)

theorem affine_temporary_disjoint {point work : Address} (r : (stateArea point).Valid)
    (a : (xyArea work).Valid) (sep : (stateArea point).Disjoint (xyArea work)) (i : Fin 2) :
    (temporary point).Disjoint (affineArea work i) := fun p both =>
  sep p ⟨coordinate_inside r 2 p both.1,affine_inside a i p both.2⟩

def readPoint (m : Arm64.Memory) (p : Address) : Point :=
  let x := (readFp6 m p).bytes
  ⟨x.c0, x.c1, x.c2⟩

def readCoordinate (m : Arm64.Memory) (p : Address) : Coordinate := (readFp2 m p).values

def readState (m : Arm64.Memory) (p : Address) : Coordinates :=
  (readCoordinate m (coordinateArea p 0).base, readCoordinate m (coordinateArea p 1).base,
    readCoordinate m (coordinateArea p 2).base)

end Crypto.BlsPsi2
