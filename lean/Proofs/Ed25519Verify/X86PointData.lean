import Proofs.Ed25519Verify.X86ArithmeticAdmission

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode (coordinate Encoding PointBytes WellFormed)
open Crypto.Ed25519.PointDecode.X86_64 (inputBytes)
open Crypto.Ed25519.PointDecode (decodeCalls decodeCalls_coordinates)
open Crypto.Ed25519.PointMul (Affine normalize)
open EthLib.Base.ByteOrder (ofLE)

set_option maxHeartbeats 1200000 in
theorem point_coordinate (s : Cpu) (p : Val) (coord : Fin 4) :
    coordinate (pointAt s p) coord = fieldAt s (p + BitVec.ofNat 64 (32 * coord.val)) := by
  apply Vector.ext
  intro i fit
  simp only [coordinate, pointAt, Vector.getElem_ofFn]
  have h := field_byte s (p + BitVec.ofNat 64 (32 * coord.val)) ⟨i, fit⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm 32] at h
  rw [← h, UInt8.ofBitVec_toBitVec]
  rw [Nat.mul_comm coord.val]

set_option maxHeartbeats 2000000 in
theorem EntryInput.decodedPoint {profile base scope root out} (a : EntryInput profile base scope root)
    (done : DecodeResult base root (decoderChild root) out)
    {words : ArgPoint} (decoded : decodeCalls (inputBytes root) = some words) :
    ∃ (aff : Affine) (formed : WellFormed (pointAt out (out.regs.get .rsp))),
      Crypto.Reference.Ed25519VerifyRFC.decode (inputBytes root) = some aff ∧
      normalize (pointAt out (out.regs.get .rsp)) formed = aff := by
  let bytes := pointAt out (out.regs.get .rsp)
  obtain ⟨x, y, z, t⟩ := words
  have child : decodeCalls (inputBytes (decoderChild root)) = some (x, y, z, t) := by
    rw [a.rootDecodeBytes]
    exact decoded
  obtain ⟨vx, vy, vz, vt⟩ := done.value _ child
  obtain ⟨canonical, one, product⟩ := decodeCalls_coordinates decoded
  have gx : coordinate bytes 0 = x := by
    change coordinate (pointAt out (out.regs.get .rsp)) _ = _
    rw [point_coordinate, show BitVec.ofNat 64 (32 * (0 : Fin 4).val) = 0#64 by rfl,
      BitVec.add_zero, done.stack]
    exact vx
  have gy : coordinate bytes 1 = y := by
    change coordinate (pointAt out (out.regs.get .rsp)) _ = _
    rw [point_coordinate, show BitVec.ofNat 64 (32 * (1 : Fin 4).val) = 32#64 by rfl,
      done.stack]
    exact vy
  have gz : coordinate bytes 2 = z := by
    change coordinate (pointAt out (out.regs.get .rsp)) _ = _
    rw [point_coordinate, show BitVec.ofNat 64 (32 * (2 : Fin 4).val) = 64#64 by rfl,
      done.stack]
    exact vz
  have gt : coordinate bytes 3 = t := by
    change coordinate (pointAt out (out.regs.get .rsp)) _ = _
    rw [point_coordinate, show BitVec.ofNat 64 (32 * (3 : Fin 4).val) = 96#64 by rfl,
      done.stack]
    exact vt
  have represents : PointDecode.Represents (ofLE x) (ofLE y) bytes := by
    unfold PointDecode.Represents PointEncode.residue
    rw [gx, gy, gz, gt]
    exact ⟨rfl, rfl, one, product⟩
  exact decode_result (PointDecode.reference_complete canonical) represents

theorem EntryInput.keepsPoint {profile base scope root before out}
    (c : EntryInput profile base scope root)
    (s : OuterRegisters root before) (t : OuterRegisters root out) (off : Nat)
    (fit : 1176 + off + 128 ≤ 1840)
    (held : KeepsSlice before out (regionSlice (frame root) (1176+off) 128)) :
    pointAt out (out.regs.get .rsp + BitVec.ofNat 64 off) =
      pointAt before (before.regs.get .rsp + BitVec.ofNat 64 off) := by
  have h := held.point (regionSlice_valid _ _ _ c.frameValid fit) rfl
  simpa only [s.stack, t.stack, congrArg Region.base (s.regionAt off 128)] using h

theorem EntryInput.keepsField {profile base scope root before out}
    (c : EntryInput profile base scope root)
    (s : OuterRegisters root before) (t : OuterRegisters root out) (off : Nat)
    (fit : 1176 + off + 32 ≤ 1840)
    (held : KeepsSlice before out (regionSlice (frame root) (1176+off) 32)) :
    fieldAt out (out.regs.get .rsp + BitVec.ofNat 64 off) =
      fieldAt before (before.regs.get .rsp + BitVec.ofNat 64 off) := by
  have h := held.field (regionSlice_valid _ _ _ c.frameValid fit) rfl
  simpa only [s.stack, t.stack, congrArg Region.base (s.regionAt off 32)] using h

end Crypto.Ed25519.Verify.X86_64
