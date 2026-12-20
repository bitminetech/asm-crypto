import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeCall
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptHeader

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine)

def first : List Instr := [
  .ldr .W64 .X64 false .x27 (.Offset .sp 56),
  .moveWide .W64 .MOVZ .x9 160 0,
  .dataProc3 .W64 .MADD .x9 .x9 .x25 .xzr,
  .addSubImm .W64 .ADD .x10 .x9 32 false,
  .addSubImm .W64 .ADD .x9 .x9 56 false,
  .moveWide .W64 .MOVZ .x11 24 0,
  .stp .W64 .x9 .x11 (.Offset .x27 0),
  .str .X64 .x10 (.Offset .x27 16)]

def domain : List Instr := [
  .adr false .x9 11396,
  .ldp .W64 false .x10 .x11 (.Offset .x9 0),
  .stp .W64 .x10 .x11 (.Offset .x27 24),
  .moveWide .W64 .MOVZ .x10 16 48,
  .dataProc1 .W64 .REV .x11 .x25,
  .stp .W64 .x10 .x11 (.Offset .x27 40)]

def reset : List Instr := [
  .addSubImm .W64 .ADD .x28 .x27 56 false,
  .moveWide .W64 .MOVZ .x26 0 0]

def ops := first ++ domain ++ reset

theorem linked {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program p) 380 ops = true := by
  have all : arm64ShaCalls.all (fun q =>
      checkStraightLine (Calls.program q) 380 ops) = true := by decide +kernel
  exact List.all_eq_true.mp all p profile

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
