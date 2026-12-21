import Proofs.KzgRecoverCellsAndKzgProofs.ARMSpectralPlan
import Proofs.KzgRecoverCellsAndKzgProofs.PointwiseWrite
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Products

open Pointwise (Stage)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.BlsFp12Conjugate.ARM64 (move)

def call : Stage → CellRoutine.Call
  | .times => ⟨796,"crypto_kzg_fr_mul",-15248⟩
  | .quotient => ⟨976,"crypto_kzg_fr_mul",-15248⟩

def offset : Stage → Nat
  | .times => 780
  | .quotient => 960

def code : Stage → List Instr
  | .times => [.addSubShift .W64 .ADD .x0 .x28 .x25 .LSL 5,
    .addSubShift .W64 .ADD .x1 .x26 .x25 .LSL 5,.addSubImm .W64 .ADD .x2 .x22 386 true,
    .addSubImm .W64 .ADD .x2 .x2 1056 false]
  | .quotient => [.addSubShift .W64 .ADD .x0 .x26 .x25 .LSL 5,
    .addSubShift .W64 .ADD .x1 .x27 .x25 .LSL 5,.addSubImm .W64 .ADD .x2 .x22 386 true,
    .addSubImm .W64 .ADD .x2 .x2 1056 false]

def checked (b : Stage) :=
  checkStraightLine (Calls.program .recover) (offset b) (code b)

theorem linked (b : Stage) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Stage) : call b ∈ Calls.calls .recover := by
  cases b <;> decide +kernel

def Grants (_c : Context) (b : Stage) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Stage) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b)
    (linked b) pc image grants

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Products
