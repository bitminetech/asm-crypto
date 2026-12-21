import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerStart
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def call : CellRoutine.Call := ⟨756,"crypto_kzg_fr_mul",-12992⟩

inductive Block where
  | status | empty | seed | test | args | back

def offset : Block → Nat
  | .status => 688
  | .empty => 692
  | .seed => 696
  | .test => 732
  | .args => 740
  | .back => 760

def code : Block → List Instr
  | .status => [.cbz .W64 true .x0 1152]
  | .empty => [.cbz .W64 false .x26 76]
  | .seed => [
    .ldr .W64 .X64 false .x27 (.Offset .sp 40),.adr false .x11 7356,
    .addSubImm .W64 .ADD .x11 .x11 40 false,.addSubImm .W64 .ADD .x12 .x27 0 false,
    .ldp .W64 false .x9 .x10 (.Offset .x11 0),.stp .W64 .x9 .x10 (.Offset .x12 0),
    .ldp .W64 false .x9 .x10 (.Offset .x11 16),.stp .W64 .x9 .x10 (.Offset .x12 16),
    .moveWide .W64 .MOVZ .x28 1 0]
  | .test => [.addSubShift .W64 .SUBS .xzr .x28 .x26 .LSL 0,.bCond .CS 32]
  | .args => [.addSubShift .W64 .ADD .x2 .x27 .x28 .LSL 5,
    .addSubImm .W64 .SUB .x0 .x2 32 false,.addSubImm .W64 .ADD .x1 .x24 64 true,
    .addSubImm .W64 .ADD .x1 .x1 0 false]
  | .back => [.addSubImm .W64 .ADD .x28 .x28 1 false,.b (-32#64)]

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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
