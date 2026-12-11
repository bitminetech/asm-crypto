import Proofs.X25519.RISCV64SailPath
import Proofs.X25519.RISCV64InverseCall
import Proofs.Poly1305.RISCV64SailReplay

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (DecodedBytes instructionAt decodedBytes)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded sail_head_fetch loaded_after_instruction)

private theorem poly_site {bytes : List (Array UInt8)} {off : Nat} {op : Crypto.Poly1305.RISCV64.Op}
    (parsed : Crypto.Poly1305.RISCV64.decodeAt bytes off = some op) :
    Nonempty (DecodedBytes Crypto.Poly1305.RISCV64.decodeChunk Crypto.Poly1305.RISCV64.Op.width bytes 0 off op) := by
  unfold Crypto.Poly1305.RISCV64.decodeAt instructionAt at parsed
  obtain ⟨starts, decoded, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨item, found, selected⟩ := Option.bind_eq_some_iff.mp lookup
  have same : item = (off, op) := Prod.ext (by simpa using List.find?_some found) (Option.some.inj selected)
  have hit := List.mem_of_find?_eq_some found
  rw [same] at hit
  exact decodedBytes decoded hit

theorem NativePath.of_poly {base : Addr} {s out : CPU} {ops : List Crypto.Poly1305.RISCV64.Op}
    {image : Image} {events : List (List Access)}
    (run : Crypto.Poly1305.RISCV64.Replay image.bytes (image.address base) s ops events out)
    (decode : image.decode = fun bytes =>
      (Crypto.Poly1305.RISCV64.decodeChunk bytes).map (fun op => .core (.core op)))
    (code : loaded image.bytes (image.address base) s) (grant : CodeGrants image.bytes (image.address base) s) :
    NativePath base s events out := by
  induction run with
  | nil => exact .nil _
  | @step s out op ops events fetched accesses later ih =>
    let atByte := (s.pc - image.address base).toNat
    have pos : s.pc = image.address base + BitVec.ofNat 64 atByte := (address_reconstruct _ _).symm
    unfold Crypto.Poly1305.RISCV64.fetch at fetched
    obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
    have again := Crypto.Poly1305.RISCV64.fetch_loaded code pos (s.pc - image.address base).isLt parsed
    have equal : expected = op := by
      apply Option.some.inj
      exact again.symm.trans fetched
    subst expected
    obtain ⟨atSite⟩ := poly_site parsed
    have site : DecodedBytes image.decode Op.width image.bytes 0 atByte (.core (.core op)) :=
      ⟨atSite.before, atSite.bytes, atSite.after, atSite.partition, atSite.address,
        by simp only [decode, atSite.decoded, Option.map_some], atSite.size⟩
    have even : s.pc.toNat % 2 = 0 := by
      have aligned := List.all_eq_true.mp accesses _ (sail_head_fetch op s)
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp aligned).1
    exact .step site pos even accesses (ih (loaded_after_instruction code grant accesses) (grant.keep op))

private theorem multiply_code (base : Addr) :
    Crypto.X25519.Invert.RISCV64.Routine.multiply.address (inverseBase base) = (Image.leaf .mul).address base := by
  change base + BitVec.ofNat 64 (routineOffset .invert) +
      BitVec.ofNat 64 Crypto.X25519.Invert.RISCV64.multiplyOffset = base + BitVec.ofNat 64 (routineOffset .mul)
  rw [BitVec.add_assoc]
  rfl

private theorem native_inverse_code (base : Addr) :
    Crypto.X25519.Invert.RISCV64.Routine.invert.address (inverseBase base) = (Image.leaf .invert).address base := by
  unfold Crypto.X25519.Invert.RISCV64.Routine.address
  change (Image.leaf .invert).address base + 0#64 = _
  rw [BitVec.add_zero]

set_option maxRecDepth 16384 in
private def inverse_multiply_body {off : Nat} {op : Op}
    (site : DecodedBytes Crypto.X25519.Invert.RISCV64.decodeChunk Op.width
      Crypto.X25519.Invert.RISCV64.Routine.multiply.bytes 0 off op) :
    DecodedBytes (Image.leaf .mul).decode Op.width (Image.leaf .mul).bytes 0 off op := by
  have present : site.bytes ∈ Crypto.X25519.Invert.RISCV64.Routine.multiply.bytes :=
    (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have every : (Crypto.X25519.Mul.Standard.RISCV64.instructions.all fun chunk =>
      chunk != #[0x33, 0x53, 0x23, 0x01]) = true := by decide +kernel
  have noShift : site.bytes ≠ #[0x33, 0x53, 0x23, 0x01] := by
    intro h
    have accepted := List.all_eq_true.mp every _ present
    rw [h] at accepted
    contradiction
  have cert := site.decoded
  unfold Crypto.X25519.Invert.RISCV64.decodeChunk at cert
  rw [if_neg noShift] at cert
  have decoded : (Image.leaf .mul).decode site.bytes = some op := by
    unfold Image.decode
    unfold Crypto.AES128CTR.RISCV64.decodeChunk at cert
    have regular : (Crypto.X25519.Mul.Standard.RISCV64.instructions.all fun chunk =>
        (Crypto.Poly1305.RISCV64.decodeChunk chunk).isSome) = true := by decide +kernel
    have any := List.all_eq_true.mp regular _ present
    obtain ⟨body, h⟩ := Option.isSome_iff_exists.mp any
    simp only [h, Option.map_some] at cert ⊢
    exact cert
  exact ⟨site.before, site.bytes, site.after, site.partition, site.address, decoded, site.size⟩

set_option maxRecDepth 8192 in
theorem NativePath.of_inverse {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Crypto.X25519.Invert.RISCV64.LinkedReplay (inverseBase base) s events out)
    (code : Crypto.X25519.Invert.RISCV64.LinkedCodeLoaded (inverseBase base) s.mem) :
    NativePath base s events out := by
  induction run with
  | nil => exact .nil _
  | @step s out r op events fetched grants later ih =>
    let off := (s.pc - r.address (inverseBase base)).toNat
    have pc : s.pc = r.address (inverseBase base) + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    unfold Crypto.X25519.Invert.RISCV64.Routine.fetch at fetched
    obtain ⟨wanted, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
    have same := r.fetch_loaded code pc (s.pc - r.address (inverseBase base)).isLt parsed
    have equal : wanted = op := Option.some.inj (same.symm.trans fetched)
    subst wanted
    obtain ⟨site⟩ := r.decoded_bytes parsed
    have seen : Access.fetch s.pc op.width ∈ op.accesses s := by
      cases op with
      | shiftRight => simp [Op.accesses, Op.width]
      | core inner =>
        cases inner
        · exact sail_head_fetch _ _
        all_goals simp [Op.accesses, Op.width, Crypto.AES128CTR.RISCV64.Op.accesses,
          Crypto.AES128CTR.RISCV64.Op.width]
    have even : s.pc.toNat % 2 = 0 :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grants _ seen)).1
    have rest := ih (code.after_step grants)
    cases r with
    | invert =>
      rw [native_inverse_code] at pc
      exact .step (image := .leaf .invert) site pc even grants rest
    | multiply =>
      rw [multiply_code] at pc
      exact .step (inverse_multiply_body site) pc even grants rest

end Crypto.X25519.Ladder.RISCV64
