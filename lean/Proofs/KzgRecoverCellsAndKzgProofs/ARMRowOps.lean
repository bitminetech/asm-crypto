import Proofs.KzgRecoverCellsAndKzgProofs.ARMOrderGate
import Proofs.KzgRecoverCellsAndKzgProofs.ARMParseSite
import Proofs.KzgRecoverCellsAndKzgProofs.CellValues

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)
open Blocks (Context Installed Path)

inductive Block where
  | init | test | args | result | back

def offset : Block → Nat
  | .init => 180
  | .test => 184
  | .args => 192
  | .result => 208
  | .back => 212

def code : Block → List Instr
  | .init => [.moveWide .W64 .MOVZ .x26 0 0]
  | .test => [.addSubShift .W64 .SUBS .xzr .x26 .x25 .LSL 0,.bCond .CS 32]
  | .args => [.addSubShift .W64 .ADD .x2 .x22 .x26 .LSL 11,
    .addSubShift .W64 .ADD .x0 .x21 .x26 .LSL 11,.adr false .x1 1064]
  | .result => [.cbz .W64 true .x0 868]
  | .back => [.addSubImm .W64 .ADD .x26 .x26 1 false,.b (-32#64)]

def call : Crypto.Kzg.BatchImages.CellRoutine.Call := ⟨204,"crypto_kzg_blob_to_poly",-12000⟩

theorem member : call ∈ Calls.calls .recover := by
  decide +kernel

def checked (k : Block) :=
  checkStraightLine (Calls.program .recover) (offset k) (code k)

theorem linked (k : Block) : checked k = true := by
  cases k
  all_goals decide +kernel

def Grants (_c : Context) (b : Block) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Block) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b) (linked b) pc image grants

#print axioms member
#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
