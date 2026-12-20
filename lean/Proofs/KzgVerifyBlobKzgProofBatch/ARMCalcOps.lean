import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointCall
import Proofs.KzgVerifyBlobKzgProof.ARMCalcSteps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def offset (eval : Bool) : Nat := if eval then 308 else 272
def call (eval : Bool) : Call :=
  if eval then (340,"crypto_kzg_evaluate",-3120) else (304,"crypto_kzg_challenge",-4928)
def capacity (eval : Bool) : BitVec 64 := if eval then 393216 else 131240

def indexed (dst src : Reg) : Instr := .addSubShift .W64 .ADD dst src .x26 .LSL 5
def headOps (eval : Bool) : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .sp (if eval then 24 else 16)),indexed .x3 .x9] ++
  (if eval then [move .x1 .x23,.ldr .W64 .X64 false .x9 (.Offset .sp 16),indexed .x0 .x9]
   else [.addSubShift .W64 .ADD .x0 .x20 .x26 .LSL 17,.moveWide .W64 .MOVZ .x9 48 0,
     .dataProc3 .W64 .MADD .x1 .x26 .x9 .x21]) ++ [.addSubImm .W64 .ADD .x2 .x23 32 true]
def amount (eval : Bool) : Instr :=
  if eval then .moveWide .W64 .MOVZ .x9 6 16 else .ldrLit .W64 false .x9 18200
def storeOp : Instr := .str .W64 .x9 (.Offset .x2 0)

def checked (p : Placement) (eval : Bool) :=
  checkStraightLine (Calls.program p) (offset eval) (headOps eval) &&
    decide (decodeAt (Calls.program p) (offset eval + 24) = some (amount eval)) &&
    checkStraightLine (Calls.program p) (offset eval + 28) [storeOp]

theorem linked (eval : Bool) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checked p eval = true ∧ call eval ∈ arm64Calls := by
  have all : arm64ShaCalls.all (fun q => checked q eval) = true := by cases eval <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases eval <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
