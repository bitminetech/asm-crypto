import Proofs.KzgVerifyCellKzgProofBatch.ARMExpansionPair
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

inductive Block where
  | init | test | lookup | args | copy | back

def offset : Block → Nat
  | .init => 1036
  | .test => 1040
  | .lookup => 1048
  | .args => 1052
  | .copy => 1072
  | .back => 1088

def code : Block → List Instr
  | .init => [.moveWide .W64 .MOVZ .x27 0 0]
  | .test => [.addSubShift .W64 .SUBS .xzr .x27 .x26 .LSL 0,.bCond .CS 52]
  | .lookup => [.ldr .W64 .X64 false .x9 (.RegOffset .x21 .x27 .UXTX 3)]
  | .args => [.addSubShift .W64 .ADD .x9 .x24 .x9 .LSL 11,
    .ldr .W64 .X64 false .x10 (.Offset .sp 56),
    .addSubShift .W64 .ADD .x10 .x10 .x27 .LSL 5,
    .addSubImm .W64 .ADD .x11 .x9 0 false,.addSubImm .W64 .ADD .x12 .x10 0 false]
  | .copy => [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16),.stp .W64 .x9 .x10 (.PostIndex .x12 16),
    .ldp .W64 false .x9 .x10 (.PostIndex .x11 16),.stp .W64 .x9 .x10 (.PostIndex .x12 16)]
  | .back => [.addSubImm .W64 .ADD .x27 .x27 1 false,.b (-52#64)]

def checked (b : Block) :=
  checkStraightLine (Calls.program .verify) (offset b) (code b)

theorem linked (b : Block) : checked b = true := by
  cases b <;> decide +kernel

def Grants (_c : Context) (b : Block) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Block) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b)
    (linked b) pc image grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
