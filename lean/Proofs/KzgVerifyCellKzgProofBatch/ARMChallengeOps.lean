import Proofs.KzgVerifyCellKzgProofBatch.ARMValidationInputs

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 42000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge

open Blocks (Context Path Installed Passed)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def header : List Instr := [
  .addSubImm .W64 .ADD .x28 .x24 67 true,
  .addSubImm .W64 .ADD .x28 .x28 40 false,
  .ldr .W64 .X64 false .x9 (.Offset .sp 88),
  .ldr .W64 .X64 false .x10 (.Offset .sp 0),
  .stp .W64 .x9 .x10 (.Offset .x28 0),
  .ldr .W64 .X64 false .x10 (.Offset .sp 8),
  .stp .W64 .x26 .x10 (.Offset .x28 16),
  .stp .W64 .x21 .x22 (.Offset .x28 32),
  .str .X64 .x23 (.Offset .x28 48)]

def setup : List Instr := [
  .logicalShift .W64 .ORR .x0 .xzr .x28 .LSL 0,
  .ldr .W64 .X64 false .x1 (.Offset .sp 72),
  .addSubImm .W64 .ADD .x2 .x24 64 true,
  .addSubImm .W64 .ADD .x2 .x2 0 false]

def size : List Instr := [
  .ldr .W64 .X64 false .x9 (.Offset .x0 0),
  .ldr .W64 .X64 false .x10 (.Offset .x0 16),
  .moveWide .W64 .MOVZ .x11 48 0,
  .dataProc3 .W64 .MADD .x9 .x9 .x11 .xzr,
  .moveWide .W64 .MOVZ .x11 2112 0,
  .dataProc3 .W64 .MADD .x9 .x10 .x11 .x9,
  .addSubImm .W64 .ADD .x9 .x9 112 false,
  .str .X64 .x9 (.Offset .x1 0)]

def ops := header ++ setup ++ size
def checked := checkStraightLine (Calls.program .verify) 600 ops

theorem linked : checked = true := by
  decide +kernel

theorem replay {c : Context} {l : Layout} {v : Input} {s t : State}
    {p : Table.Prefix} {ys ps} (h : Proofs.Completed c l v s p ys ps t) (grants : (runDecoded ops t).status = .Running) :
    Path c t (decodedEvents ops t) (runDecoded ops t) := by
  exact Placed.sequence (instructions := ops) (start := 600) linked h.pc h.image grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
