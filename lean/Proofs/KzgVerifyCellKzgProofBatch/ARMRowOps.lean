import Proofs.KzgVerifyCellKzgProofBatch.ARMRowControl
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def args : Rows → List Instr
  | .commitments =>
    [.moveWide .W64 .MOVZ .x9 48 0,
     .dataProc3 .W64 .MADD .x28 .x27 .x9 .x20,
     .ldr .W64 .X64 false .x9 (.Offset .sp 88),
     .ldr .W64 .X64 false .x10 (.Offset .sp 16),
     .moveWide .W64 .MOVZ .x11 144 0,
     .dataProc3 .W64 .MADD .x1 .x9 .x11 .x10,move .x0 .x28]
  | .cells =>
    [.ldr .W64 .X64 false .x9 (.Offset .sp 32),
     .addSubShift .W64 .ADD .x2 .x9 .x27 .LSL 11,
     .addSubShift .W64 .ADD .x0 .x22 .x27 .LSL 11,.adr false .x1 2988]
  | .proofs =>
    [.moveWide .W64 .MOVZ .x9 48 0,
     .dataProc3 .W64 .MADD .x0 .x27 .x9 .x23,
     .ldr .W64 .X64 false .x9 (.Offset .sp 24),
     .moveWide .W64 .MOVZ .x10 144 0,
     .dataProc3 .W64 .MADD .x1 .x27 .x10 .x9]

def reset : List Instr := [.moveWide .W64 .MOVZ .x27 0 0]
def resultTest (r : Rows) : List Instr :=
  [.cbz .W64 true .x0 (match r with | .commitments => 1556 | .cells => 1300 | .proofs => 1308)]

def call : Rows → CellRoutine.Call
  | .commitments => ⟨328,"crypto_kzg_validate_g1",-8784⟩
  | .cells => ⟨536,"crypto_kzg_blob_to_poly",-9744⟩
  | .proofs => ⟨584,"crypto_kzg_validate_g1",-8784⟩

def bodyStart : Rows → Nat
  | .commitments => 300
  | .cells => 520
  | .proofs => 564

inductive Block where
  | test | back | args | resultTest

def offset (r : Rows) : Block → Nat
  | .test => (site r).start
  | .back => (site r).increment
  | .args => bodyStart r
  | .resultTest => (call r).1 + 4

def code (r : Rows) : Block → List Instr
  | .test => test r
  | .back => back r
  | .args => args r
  | .resultTest => resultTest r

def checked (r : Rows) (b : Block) :=
  checkStraightLine (Calls.program .verify) (offset r b) (code r b)

theorem linked (r : Rows) (b : Block) : checked r b = true := by
  cases r <;> cases b <;> decide +kernel

theorem member (r : Rows) : call r ∈ Calls.calls .verify := by
  cases r <;> decide +kernel

def Grants (_c : Context) (r : Rows) (b : Block) (s : State) :=
  (runDecoded (code r b) s).status = .Running

theorem replay {c : Context} (r : Rows) (b : Block) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset r b))
    (image : Installed c s) (grants : Grants c r b s) :
    Path c s (decodedEvents (code r b) s) (runDecoded (code r b) s) := by
  exact Placed.sequence (instructions := code r b) (start := offset r b)
    (linked r b) pc image grants

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
