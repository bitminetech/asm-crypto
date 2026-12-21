import Proofs.KzgRecoverCellsAndKzgProofs.ARMFieldNeg
import Proofs.KzgRecoverCellsAndKzgProofs.ShortProduct
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.FactorCall

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.BlsFp12Conjugate.ARM64 (move)

inductive Step where
  | mul | sub | last | neg

def call : Step → CellRoutine.Call
  | .mul => ⟨576,"crypto_kzg_fr_mul",-15248⟩
  | .sub => ⟨596,"crypto_kzg_fr_sub",-14272⟩
  | .last => ⟨624,"crypto_kzg_fr_mul",-15248⟩
  | .neg => ⟨640,"crypto_kzg_fr_neg",-14176⟩

def offset : Step → Nat
  | .mul => 560
  | .sub => 580
  | .last => 608
  | .neg => 628

def code : Step → List Instr
  | .mul => [.addSubImm .W64 .ADD .x2 .x22 386 true,.addSubImm .W64 .ADD .x2 .x2 1056 false,
    .addSubShift .W64 .ADD .x0 .x28 .x27 .LSL 5,move .x1 .x21]
  | .sub => [.addSubShift .W64 .ADD .x2 .x28 .x27 .LSL 5,.addSubImm .W64 .SUB .x0 .x2 32 false,
    .addSubImm .W64 .ADD .x1 .x22 386 true,.addSubImm .W64 .ADD .x1 .x1 1056 false]
  | .last => [move .x0 .x28,move .x1 .x21,.addSubImm .W64 .ADD .x2 .x22 386 true,
    .addSubImm .W64 .ADD .x2 .x2 1056 false]
  | .neg => [.addSubImm .W64 .ADD .x0 .x22 386 true,.addSubImm .W64 .ADD .x0 .x0 1056 false,move .x1 .x28]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.FactorCall
