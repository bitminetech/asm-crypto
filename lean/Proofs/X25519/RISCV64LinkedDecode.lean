import Proofs.X25519.RISCV64SailStep
import Proofs.X25519Invert.RISCV64SailDecode
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode
import Proofs.RISCV64.Generated.SailEd25519AddDecode
import Proofs.RISCV64.Generated.SailEd25519SubDecode
import Proofs.RISCV64.Generated.SailX25519MulA24Decode
import Proofs.X25519Cswap.Generated.SailX25519CswapDecode

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort
open Crypto.X25519.Invert.RISCV64 (Op instruction valid)

inductive Image where
  | top
  | leaf (routine : Routine)
  deriving DecidableEq

def Image.bytes : Image → List (Array UInt8)
  | .top => instructions
  | .leaf .invert => Crypto.X25519.Invert.RISCV64.instructions
  | .leaf .mul => Crypto.X25519.Mul.Standard.RISCV64.instructions
  | .leaf .add => Crypto.Ed25519.Add.RISCV64.instructions
  | .leaf .sub => Crypto.Ed25519.Sub.RISCV64.instructions
  | .leaf .mulA24 => Crypto.X25519.MulA24.RISCV64.instructions
  | .leaf .cswap => Crypto.X25519Cswap.RISCV64.instructions

def Image.address (image : Image) (base : Addr) : Addr :=
  match image with
  | .top => base
  | .leaf routine => base + BitVec.ofNat 64 (routineOffset routine)

def Image.decode : Image → Array UInt8 → Option Op
  | .top => decodeChunk
  | .leaf .invert => Crypto.X25519.Invert.RISCV64.decodeChunk
  | .leaf _ => fun bytes => (Crypto.Poly1305.RISCV64.decodeChunk bytes).map (fun op => .core (.core op))

private theorem lift_poly {m : Machine} {i : Nat} {bytes : List (Array UInt8)}
    (cert : ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk bytes m i) :
    ChunkImageDecodeAt instruction
      (fun chunk => (Crypto.Poly1305.RISCV64.decodeChunk chunk).map (fun op => .core (.core op))) bytes m i := by
  obtain ⟨width, ast, op, decoded, projected, parsed⟩ := cert
  refine ⟨width, ast, .core (.core op), decoded, ?_, ?_⟩
  · simp only [instruction, projected]
  · simp only [parsed, Option.map_some]

set_option maxRecDepth 8192 in
theorem poly_add (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < Crypto.Ed25519.Add.RISCV64.instructions.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Add.RISCV64.instructions m i := by
  apply ed25519addDecodeAtStarts m profile i
  rw [← Option.some.inj ed25519addDecodeStartsComplete]
  exact List.mem_range.mpr inside

set_option maxRecDepth 8192 in
theorem poly_sub (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < Crypto.Ed25519.Sub.RISCV64.instructions.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk
      Crypto.Ed25519.Sub.RISCV64.instructions m i := by
  have all : edSubStarts0 ++ edSubStarts1 ++ edSubStarts2 ++ edSubStarts3 =
      List.range Crypto.Ed25519.Sub.RISCV64.instructions.length := by decide +kernel
  have selected : i ∈ edSubStarts0 ++ edSubStarts1 ++ edSubStarts2 ++ edSubStarts3 := by
    rw [all]
    exact List.mem_range.mpr inside
  rcases List.mem_append.mp selected with earlier | last
  · rcases List.mem_append.mp earlier with pair | c
    · rcases List.mem_append.mp pair with a | b
      · exact edSubDecodePart0 m profile _ a
      · exact edSubDecodePart1 m profile _ b
    · exact edSubDecodePart2 m profile _ c
  · exact edSubDecodePart3 m profile _ last

set_option maxRecDepth 8192 in
theorem poly_scale (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < Crypto.X25519.MulA24.RISCV64.instructions.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk
      Crypto.X25519.MulA24.RISCV64.instructions m i := by
  have all : x25519MulA24Starts0 ++ x25519MulA24Starts1 ++ x25519MulA24Starts2 =
      List.range Crypto.X25519.MulA24.RISCV64.instructions.length := by decide +kernel
  have selected : i ∈ x25519MulA24Starts0 ++ x25519MulA24Starts1 ++ x25519MulA24Starts2 := by
    rw [all]
    exact List.mem_range.mpr inside
  rcases List.mem_append.mp selected with first | last
  · rcases List.mem_append.mp first with a | b
    · exact x25519MulA24DecodePart0 m profile _ a
    · exact x25519MulA24DecodePart1 m profile _ b
  · exact x25519MulA24DecodePart2 m profile _ last

theorem poly_swap (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < Crypto.X25519Cswap.RISCV64.instructions.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk
      Crypto.X25519Cswap.RISCV64.instructions m i := by
  apply x25519cswapDecodeAtStarts m profile i
  rw [← Option.some.inj x25519cswapDecodeStartsComplete]
  exact List.mem_range.mpr inside

set_option maxRecDepth 16384 in
theorem Image.sail_decode (image : Image) (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < image.bytes.length) :
    ChunkImageDecodeAt instruction image.decode image.bytes m i := by
  cases image with
  | top => exact x25519LadderDecode m i profile inside
  | leaf routine =>
    cases routine with
    | invert => exact x25519InvertDecode m i profile inside
    | mul => exact lift_poly (x25519MulStandardDecode m i profile inside)
    | mulA24 => exact lift_poly (poly_scale m i profile inside)
    | add => exact lift_poly (poly_add m i profile inside)
    | sub => exact lift_poly (poly_sub m i profile inside)
    | cswap => exact lift_poly (poly_swap m i profile inside)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem Image.operands_checked (image : Image) :
    (image.bytes.all fun chunk => (image.decode chunk).any valid) = true := by
  cases image with
  | top => exact image_operands_checked
  | leaf routine => cases routine <;> decide +kernel

end Crypto.X25519.Ladder.RISCV64
