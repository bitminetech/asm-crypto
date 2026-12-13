import Proofs.BlsG2Compress.ARMBytesMemory
import Proofs.BlsFp2SignBit.ARMStandardTrace

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

abbrev signSource := Crypto.BlsFp2SignBit.ARM64.StandardCall.inputRegion
abbrev signDestination := Crypto.BlsFp2SignBit.ARM64.StandardCall.outputRegion
abbrev signStack := Crypto.BlsFp2SignBit.ARM64.StandardCall.stackRegion
abbrev signScope := Crypto.BlsFp2SignBit.ARM64.StandardCall.scope

def signWork (s : State) : Region := regionSlice (frame s) 1120 432

theorem sign_work_valid {base : Address} (c : Invocation base) : (signWork c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1120 + 432 ≤ 1856; decide)

theorem sign_value_valid {base : Address} (c : Invocation base) : (signArea c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1744 + 8 ≤ 1856; decide)

theorem sign_source_valid {base : Address} (c : Invocation base) : (affineY c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1648 + 96 ≤ 1856; decide)

theorem sign_work_inside {base : Address} (c : Invocation base) :
    ∀ p, (signWork c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1120 + 432 ≤ 1856; decide)

theorem sign_value_inside {base : Address} (c : Invocation base) :
    ∀ p, (signArea c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1744 + 8 ≤ 1856; decide)

theorem sign_source_inside {base : Address} (c : Invocation base) :
    ∀ p, (affineY c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1648 + 96 ≤ 1856; decide)

structure SignGeometry (origin entry : State) : Prop where
  input : signSource entry = affineY origin
  output : signDestination entry = signArea origin
  stack : signStack entry = signWork origin

theorem sign_geometry {base : Address} {origin s : State} (cur : Cursor base origin s 164) :
    SignGeometry origin (entered .signBit s) := by
  have edge := entered_effect .signBit base s cur.pc
  constructor
  · change (⟨(entered .signBit s).readReg64 .x0, 96⟩ : Region) = _
    rw [edge.first]
    change (⟨s.sp + 96#64, 96⟩ : Region) = _
    rw [cur.stack, affine_y_eq]
  · change (⟨(entered .signBit s).readReg64 .x1, 8⟩ : Region) = _
    rw [edge.second]
    change (⟨s.sp + 192#64, 8⟩ : Region) = _
    rw [cur.stack, sign_area_eq]
  · change (⟨(entered .signBit s).sp - 432#64, 432⟩ : Region) = _
    rw [edge.stack, cur.stack, BitVec.sub_sub, signWork, frame,
      Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl

theorem sign_writes_frame {base : Address} (c : Invocation base) {s : State}
    (geometry : SignGeometry c.cpu s) (p : Address)
    (written : (signScope (Callee.signBit.base base) s).exclusive p) : (frame c.cpu).Contains p := by
  rcases written with stack | output
  · exact sign_work_inside c p (geometry.stack ▸ stack)
  · exact sign_value_inside c p (geometry.output ▸ output)

theorem sign_source_separated {base : Address} (c : Invocation base) {s : State}
    (geometry : SignGeometry c.cpu s) (p : Address)
    (written : (signScope (Callee.signBit.base base) s).exclusive p) : ¬(signSource s).Contains p := by
  rw [geometry.input]
  rcases written with stack | output
  · have before : (signWork c.cpu).Disjoint (affineY c.cpu) :=
      regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide : 1120 + 432 ≤ 1648) (by decide : 1648 + 96 ≤ 1856)
    exact fun h => before p ⟨geometry.stack ▸ stack, h⟩
  · have after : (affineY c.cpu).Disjoint (signArea c.cpu) :=
      regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide : 1648 + 96 ≤ 1744) (by decide : 1744 + 8 ≤ 1856)
    exact fun h => after p ⟨h, geometry.output ▸ output⟩

end Crypto.BlsG2Compress.ARM64
