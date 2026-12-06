import Proofs.BlsG1Add.Representation
import Reference.BlsG1AddSelect

set_option autoImplicit false

namespace Crypto.BlsG1AddSelect

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Add (project polynomial)
open Crypto.BlsG1Double (onCurve pointRegion pointValue coordinates decode readPoint)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

structure Layout where
  first : Word
  second : Word
  out : Word
  work : Word

def Layout.input (l : Layout) (second : Bool) := if second then l.second else l.first
def Layout.workspace (l : Layout) : Region := ⟨l.work,720⟩
def Layout.workHead (l : Layout) : Region := slice l.workspace 0 432
def Layout.workEnd (l : Layout) : Region := slice l.workspace 576 144
def Layout.infinity (l : Layout) : Region := pointRegion l.work

structure Resources (l : Layout) : Prop where
  inputs : ∀ second, (pointRegion (l.input second)).Valid
  outputAt : l.out = l.work+576#64
  workspace : l.workspace.Valid
  workInput : ∀ second, l.workspace.Disjoint (pointRegion (l.input second))

structure Workspace (l : Layout) (m : Arm64.Memory) : Prop where
  canonical : ∀ second, Crypto.BlsG1Neg.Valid (readPoint m (l.input second))
  curve : ∀ second, onCurve (decode (readPoint m (l.input second)))
  u1 : fieldValue m (l.work+96#64) = fromFp (project (decode (readPoint m l.first)) (decode (readPoint m l.second))).u1
  u2 : fieldValue m (l.work+144#64) = fromFp (project (decode (readPoint m l.first)) (decode (readPoint m l.second))).u2
  s1 : fieldValue m (l.work+192#64) = fromFp (project (decode (readPoint m l.first)) (decode (readPoint m l.second))).s1
  s2 : fieldValue m (l.work+240#64) = fromFp (project (decode (readPoint m l.first)) (decode (readPoint m l.second))).s2
  doubled : pointValue m (l.work+288#64) = coordinates (decode (readPoint m l.first)).double
  generic : pointValue m (l.work+576#64) = coordinates (polynomial (decode (readPoint m l.first)) (decode (readPoint m l.second)))

theorem copy_point_valid {l : Layout} (r : Resources l) (off : Nat) (fits : off+144 ≤ 720) :
    (pointRegion (l.work+BitVec.ofNat 64 off)).Valid :=
  slice_valid l.workspace off 144 r.workspace fits (by decide)

theorem copy_point_inside {l : Layout} (r : Resources l) (off : Nat) (fits : off+144 ≤ 720) (p : Word) :
    (pointRegion (l.work+BitVec.ofNat 64 off)).Contains p → l.workspace.Contains p :=
  slice_inside l.workspace off 144 r.workspace fits (by decide) p

theorem infinity_valid {l : Layout} (r : Resources l) : l.infinity.Valid := by
  simpa [Layout.infinity] using copy_point_valid r 0 (by decide)

theorem infinity_inside {l : Layout} (r : Resources l) (p : Word) :
    l.infinity.Contains p → l.workspace.Contains p := by
  simpa [Layout.infinity] using copy_point_inside r 0 (by decide) p

theorem Resources.out {l : Layout} (r : Resources l) : (pointRegion l.out).Valid := by
  rw [r.outputAt]
  exact copy_point_valid r 576 (by decide)

theorem Resources.out_inside {l : Layout} (r : Resources l) (p : Word) :
    (pointRegion l.out).Contains p → l.workspace.Contains p := by
  rw [r.outputAt]
  exact copy_point_inside r 576 (by decide) p

theorem Resources.aliases {l : Layout} (r : Resources l) (side : Bool) :
    l.out = l.input side ∨ (pointRegion l.out).Disjoint (pointRegion (l.input side)) :=
  .inr (fun p h => r.workInput side p ⟨r.out_inside p h.1,h.2⟩)

theorem Resources.out_after {l : Layout} (r : Resources l)
    (off : Nat) (fits : off+144 ≤ 576) :
    (pointRegion l.out).Disjoint (pointRegion (l.work+BitVec.ofNat 64 off)) := by
  rw [r.outputAt]
  intro p hit
  exact slices_disjoint l.workspace off 144 576 144 r.workspace fits (by change _ ≤ 720; decide)
    (by decide) (by decide) p ⟨hit.2,hit.1⟩

theorem Resources.out_infinity {l : Layout} (r : Resources l) :
    (pointRegion l.out).Disjoint l.infinity := by
  simpa [Layout.infinity] using r.out_after 0 (by decide)

theorem point_coordinates {l : Layout} {m : Arm64.Memory} (input : Workspace l m) (side : Bool) :
    pointValue m (l.input side) = coordinates (decode (readPoint m (l.input side))) :=
  (BlsG1Double.point_value _ _).trans (BlsG1Double.decode_coordinates _ (input.canonical side)).symm

end Crypto.BlsG1AddSelect
