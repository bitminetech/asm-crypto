import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationWeighted
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Expansion

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.BlsFp12Conjugate.ARM64 (move)

inductive Step where
  | roots | reverse

def call : Step → CellRoutine.Call
  | .roots => ⟨1016,"crypto_kzg_roots_of_unity",-10880⟩
  | .reverse => ⟨1032,"crypto_kzg_bit_reversal",14336⟩

def offset : Step → Nat
  | .roots => 1004
  | .reverse => 1020

def code : Step → List Instr
  | .roots => [move .x0 .x24,move .x1 .x0,.adr false .x0 2532]
  | .reverse => [move .x0 .x24,.adr false .x1 13440,.adr false .x2 13444]

def checked (b : Step) :=
  checkStraightLine (Calls.program .verify) (offset b) (code b)

theorem linked (b : Step) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Step) : call b ∈ Calls.calls .verify := by
  cases b <;> decide +kernel

def Grants (_c : Context) (b : Step) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Step) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b)
    (linked b) pc image grants

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Expansion
