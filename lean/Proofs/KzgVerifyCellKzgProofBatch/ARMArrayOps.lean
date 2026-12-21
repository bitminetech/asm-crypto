import Proofs.KzgVerifyCellKzgProofBatch.ARMScreen

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 42000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays

open Blocks (Context Path Installed Passed)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def strides : List Instr := [
  .addSubImm .W64 .ADD .x9 .x24 68 true,
  .bitfield .W64 .UBFM .x10 .x26 61 60,
  .bitfield .W64 .UBFM .x11 .x26 59 58,
  .moveWide .W64 .MOVZ .x12 144 0,
  .dataProc3 .W64 .MADD .x12 .x12 .x26 .xzr]

def store (d : BitVec 64) : Instr := .str .X64 .x9 (.Offset .sp d)
def advance (r : Reg) : Instr := .addSubShift .W64 .ADD .x9 .x9 r .LSL 0

def points := [store 0,advance .x10,store 8,advance .x10,store 16,
  advance .x12,store 24,advance .x12,store 32]
def scalars := [.addSubShift .W64 .ADD .x9 .x9 .x26 .LSL 11,store 40,
  advance .x11,store 48,advance .x11,store 56,advance .x11,store 64,advance .x11,store 72]
def finish : List Instr := [
  .moveWide .W64 .MOVZ .x13 2160 0,
  .dataProc3 .W64 .MADD .x9 .x26 .x13 .x9,
  .addSubImm .W64 .ADD .x9 .x9 112 false,store 80,
  .moveWide .W64 .MOVZ .x27 0 0,.str .X64 .xzr (.Offset .sp 88)]

def ops := strides ++ points ++ scalars ++ finish
def checked := checkStraightLine (Calls.program .verify) 172 ops

theorem linked : checked = true := by
  decide +kernel

theorem replay {c : Context} {l : Layout} {v : Input} {s t : State}
    (p : Passed c l v s t) (grants : (runDecoded ops t).status = .Running) :
    Path c t (decodedEvents ops t) (runDecoded ops t) := by
  exact Placed.sequence (instructions := ops) (start := 172) linked p.pc p.image grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays
