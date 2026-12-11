import Proofs.BlsFp2Sgn0.RISCVProjection
import Proofs.BlsFp2Sgn0.RISCVEntry

namespace Crypto.BlsFp2Sgn0.RISCV64
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op checkFragment decodeChunk)
open Crypto.Keccak256 (byteLength)

def prefixBytes := riscvInstructions.take 29
def flagBytes := [riscvInstructions[29]!]
def suffixBytes := riscvInstructions.drop 30

theorem wrapper_partition : prefixBytes ++ flagBytes ++ suffixBytes = riscvInstructions := by decide +kernel
theorem prefix_extent : byteLength prefixBytes = 68 := by decide +kernel
theorem flag_extent : byteLength flagBytes = 4 := by decide +kernel

inductive Image
  | beforeFlag | flag | afterFlag
  | canonical (image : Crypto.BlsFpCanonical.RISCV64.StandardCall.Image)

def Image.bytes : Image → List (Array UInt8)
  | .beforeFlag => prefixBytes
  | .flag => flagBytes
  | .afterFlag => suffixBytes
  | .canonical r => r.bytes

def Image.address (base : Addr) : Image → Addr
  | .beforeFlag => base
  | .flag => base + 68#64
  | .afterFlag => base + 72#64
  | .canonical r => r.address (canonicalBase base)

def Image.poly : Image → Prop
  | .flag => False
  | _ => True

set_option maxRecDepth 14000 in
theorem Image.valid (image : Image) (poly : image.poly) :
    (image.bytes.all fun b => (decodeChunk b).any validPoly) = true := by
  cases image with
  | beforeFlag | afterFlag => decide +kernel
  | flag => exact poly.elim
  | canonical child =>
    cases child
    · exact Crypto.BlsFpCanonical.RISCV64.StandardCall.wrapper_valid
    · exact Crypto.BlsFpMul.RISCV64.StandardCall.operand_forms

private theorem legacy_exists {image : Image} (poly : image.poly) {i : Nat} (inside : i < image.bytes.length) :
    ∃ op, decodeChunk image.bytes[i]! = some op := by
  have member := List.getElem_mem (l := image.bytes) inside
  have supported := List.all_eq_true.mp (image.valid poly) _ (show image.bytes[i]! ∈ image.bytes by
    simpa only [getElem!_pos image.bytes i inside] using member)
  cases decoded : decodeChunk image.bytes[i]! with
  | none => simp only [decoded, Option.any_none, Bool.false_eq_true] at supported
  | some op => exact ⟨op, rfl⟩

theorem Image.certificate (image : Image) (poly : image.poly) (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < image.bytes.length) : ChunkImageDecodeAt polyInstruction decodeChunk image.bytes m i := by
  cases image with
  | beforeFlag =>
    have all : i < riscvInstructions.length := by
      change i < prefixBytes.length at inside
      simp only [prefixBytes, List.length_take] at inside
      omega
    have chunk : prefixBytes[i]! = riscvInstructions[i]! := by
      rw [getElem!_pos prefixBytes i inside, getElem!_pos riscvInstructions i all]
      simp only [prefixBytes, List.getElem_take]
    obtain ⟨op, supported⟩ := legacy_exists (image := .beforeFlag) trivial inside
    change decodeChunk prefixBytes[i]! = some op at supported
    rw [chunk] at supported
    have check := project_wrapper_chunk m profile all supported
    simpa only [ChunkImageDecodeAt, Image.bytes, chunk] using check
  | flag => exact poly.elim
  | afterFlag =>
    have all : 30 + i < riscvInstructions.length := by
      change i < suffixBytes.length at inside
      simp only [suffixBytes, List.length_drop] at inside
      omega
    have chunk : suffixBytes[i]! = riscvInstructions[30 + i]! := by
      rw [getElem!_pos suffixBytes i inside, getElem!_pos riscvInstructions (30 + i) all]
      simp only [suffixBytes, List.getElem_drop]
    obtain ⟨op, supported⟩ := legacy_exists (image := .afterFlag) trivial inside
    change decodeChunk suffixBytes[i]! = some op at supported
    rw [chunk] at supported
    have check := project_wrapper_chunk m profile all supported
    simpa only [ChunkImageDecodeAt, Image.bytes, chunk] using check
  | canonical child =>
    cases child
    · exact Crypto.BlsFpCanonical.RISCV64.StandardCall.wrapper_certificate m i profile inside
    · exact Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate m i profile inside

def coreOps (ops : List ExtendedOp) : List Op := ops.filterMap fun
  | .core op => some op
  | _ => none

def firstTransfer := coreOps (beforeFirst ++ [firstCall])
def lowScan := coreOps beforeFold
def foldLoop := coreOps foldStep
def secondTransfer := coreOps (beforeSecond ++ [secondCall])
def exitCode := coreOps emit ++ Crypto.BlsFpCanonical.RISCV64.epilogue

theorem first_exact : firstTransfer.map Crypto.AES128CTR.RISCV64.Op.core = beforeFirst ++ [firstCall] := by decide +kernel
theorem low_exact : lowScan.map Crypto.AES128CTR.RISCV64.Op.core = beforeFold := by decide +kernel
theorem fold_exact : foldLoop.map Crypto.AES128CTR.RISCV64.Op.core = foldStep := by decide +kernel
theorem second_exact :
    Crypto.AES128CTR.RISCV64.Op.setIfZero 20#5 5#5 :: secondTransfer.map Crypto.AES128CTR.RISCV64.Op.core = beforeSecond ++ [secondCall] := by decide +kernel
theorem exit_exact : exitCode.map Crypto.AES128CTR.RISCV64.Op.core = emit ++ Crypto.BlsFpCanonical.RISCV64.epilogue.map Crypto.AES128CTR.RISCV64.Op.core := by
  decide +kernel

theorem first_checked : checkFragment prefixBytes 0 firstTransfer = true := by decide +kernel
theorem low_checked : checkFragment prefixBytes 40 lowScan = true := by decide +kernel
theorem fold_checked : checkFragment prefixBytes 52 foldLoop = true := by decide +kernel
theorem second_checked : checkFragment suffixBytes 0 secondTransfer = true := by decide +kernel
theorem exit_checked : checkFragment suffixBytes 10 exitCode = true := by decide +kernel

end Crypto.BlsFp2Sgn0.RISCV64
