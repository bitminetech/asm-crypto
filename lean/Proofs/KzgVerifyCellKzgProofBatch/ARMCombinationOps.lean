import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearArgs
import Proofs.KzgVerifyCellKzgProofBatch.ARMProofInputs
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open VerifyBlobKzgProofBatch.ARM64.LinearArgs (store arrange)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def offset : Linear → Nat
  | .proofs => 768
  | .commitments => 936
  | .interpolant => 1260
  | .scaled => 1412

def call : Linear → CellRoutine.Call
  | .proofs => ⟨832,"crypto_kzg_g1_lincomb",-8000⟩
  | .commitments => ⟨1000,"crypto_kzg_g1_lincomb",-8000⟩
  | .interpolant => ⟨1324,"crypto_kzg_g1_lincomb",-8000⟩
  | .scaled => ⟨1476,"crypto_kzg_g1_lincomb",-8000⟩

def gap (b : Linear) := BitVec.ofNat 64 (b.result - 266240)

def fetch (b : Linear) : List Instr := [
  .addSubImm .W64 .ADD .x0 .x24 65 true,.addSubImm .W64 .ADD .x0 .x0 (gap b) false] ++
  (match b with
  | .interpolant => [.addSubImm .W64 .ADD .x1 .x19 144 true,move .x2 .x28,
      .moveWide .W64 .MOVZ .x3 64 0]
  | .commitments => [.ldr .W64 .X64 false .x1 (.Offset .sp 16),
      .ldr .W64 .X64 false .x2 (.Offset .sp 48),.ldr .W64 .X64 false .x3 (.Offset .sp 88)]
  | .proofs => [.ldr .W64 .X64 false .x1 (.Offset .sp 24),
      .ldr .W64 .X64 false .x2 (.Offset .sp 40),move .x3 .x26]
  | .scaled => [.ldr .W64 .X64 false .x1 (.Offset .sp 24),
      .ldr .W64 .X64 false .x2 (.Offset .sp 64),move .x3 .x26]) ++
  [.ldr .W64 .X64 false .x4 (.Offset .sp 80)]

def code (b : Linear) := fetch b ++ store ++ arrange

def checked (b : Linear) :=
  checkStraightLine (Calls.program .verify) (offset b) (code b)

theorem linked (b : Linear) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Linear) : call b ∈ Calls.calls .verify := by
  cases b <;> decide +kernel

def Grants (_c : Context) (b : Linear) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Linear) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b)
    (linked b) pc image grants

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
