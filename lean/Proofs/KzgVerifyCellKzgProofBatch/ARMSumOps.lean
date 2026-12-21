import Proofs.KzgVerifyCellKzgProofBatch.ARMClearJourney
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def call : CellRoutine.Call := ⟨908,"crypto_kzg_fr_add",-12112⟩

inductive Block where
  | test | lookup | args | copy | back

def offset : Block → Nat
  | .test => 868
  | .lookup => 876
  | .args => 884
  | .copy => 912
  | .back => 928

def code : Block → List Instr
  | .test => [.addSubShift .W64 .SUBS .xzr .x27 .x26 .LSL 0,.bCond .CS 64]
  | .lookup => [.ldr .W64 .X64 false .x9 (.Offset .sp 8),
    .ldr .W64 .X64 false .x9 (.RegOffset .x9 .x27 .UXTX 3)]
  | .args => [.ldr .W64 .X64 false .x10 (.Offset .sp 48),
    .addSubShift .W64 .ADD .x28 .x10 .x9 .LSL 5,.logicalShift .W64 .ORR .x0 .xzr .x28 .LSL 0,
    .ldr .W64 .X64 false .x10 (.Offset .sp 40),
    .addSubShift .W64 .ADD .x1 .x10 .x27 .LSL 5,.addSubImm .W64 .ADD .x2 .sp 112 false]
  | .copy => [.ldp .W64 false .x9 .x10 (.Offset .sp 112),.ldp .W64 false .x11 .x12 (.Offset .sp 128),
    .stp .W64 .x9 .x10 (.Offset .x28 0),.stp .W64 .x11 .x12 (.Offset .x28 16)]
  | .back => [.addSubImm .W64 .ADD .x27 .x27 1 false,.b (-64#64)]

def checked (b : Block) :=
  checkStraightLine (Calls.program .verify) (offset b) (code b)

theorem linked (b : Block) : checked b = true := by
  cases b <;> decide +kernel

theorem member : call ∈ Calls.calls .verify := by
  decide +kernel

def Grants (_c : Context) (b : Block) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Block) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b)
    (linked b) pc image grants

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
