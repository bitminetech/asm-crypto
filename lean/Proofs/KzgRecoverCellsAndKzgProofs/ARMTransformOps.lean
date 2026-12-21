import Proofs.KzgRecoverCellsAndKzgProofs.ARMTransformRoots
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.BlsFp12Conjugate.ARM64 (move)

inductive Step where
  | roots | reverse | reduced

def call : Step → CellRoutine.Call
  | .roots => ⟨236,"crypto_kzg_roots_of_unity",-13136⟩
  | .reverse => ⟨328,"crypto_kzg_bit_reversal",12080⟩
  | .reduced => ⟨344,"crypto_kzg_roots_of_unity",-13136⟩

def offset : Step → Nat
  | .roots => 220
  | .reverse => 316
  | .reduced => 332

def code : Step → List Instr
  | .roots => [.addSubImm .W64 .ADD .x27 .x22 128 true,move .x0 .x27,move .x1 .x0,.adr false .x0 1056]
  | .reverse => [move .x0 .x28,.adr false .x1 11888,.adr false .x2 11892]
  | .reduced => [.addSubImm .W64 .ADD .x0 .x22 384 true,move .x1 .x0,.adr false .x0 932]

def checked (b : Step) :=
  checkStraightLine (Calls.program .recover) (offset b) (code b)

theorem linked (b : Step) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Step) : call b ∈ Calls.calls .recover := by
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
