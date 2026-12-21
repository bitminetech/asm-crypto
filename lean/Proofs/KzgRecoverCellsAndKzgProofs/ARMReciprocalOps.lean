import Proofs.KzgRecoverCellsAndKzgProofs.ARMCosetPlan
import Proofs.KzgRecoverCellsAndKzgProofs.Transforms
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Inverting

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.BlsFp12Conjugate.ARM64 (move)

def call : CellRoutine.Call :=
  ⟨948,"crypto_kzg_batch_inverse",11696⟩

def offset : Nat := 936

def code : List Instr :=
  [.addSubImm .W64 .ADD .x2 .x22 320 true,move .x0 .x28,.adr false .x1 344]

def checked :=
  checkStraightLine (Calls.program .recover) (offset) (code)

theorem linked : checked = true := by
  decide +kernel

theorem member : call ∈ Calls.calls .recover := by
  decide +kernel

def Grants (_c : Context) (s : State) :=
  (runDecoded (code) s).status = .Running

theorem replay {c : Context} (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset))
    (image : Installed c s) (grants : Grants c  s) :
    Path c s (decodedEvents (code) s) (runDecoded (code) s) := by
  exact Placed.sequence (instructions := code) (start := offset)
    (linked) pc image grants

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Inverting
