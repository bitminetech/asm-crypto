import Proofs.KzgVerifyBlobKzgProofBatch.LinearFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def offset : Linear → Nat
  | .proofs => 656
  | .products => 772
  | .differences => 1036
def call (l : Linear) : Call := (offset l + 64,"crypto_kzg_g1_lincomb",-4432)
def gap (l : Linear) : BitVec 64 := BitVec.ofNat 64 (l.result - 524288)

def point (l : Linear) : BitVec 64 := if l = .differences then 48 else 8
def scalar (l : Linear) : BitVec 64 := if l = .products then 40 else 32
def fetch (l : Linear) : List Instr := [
  .addSubImm .W64 .ADD .x0 .x23 128 true,.addSubImm .W64 .ADD .x0 .x0 (gap l) false,
  .ldr .W64 .X64 false .x1 (.Offset .sp (point l)),.ldr .W64 .X64 false .x2 (.Offset .sp (scalar l)),
  move .x3 .x25,.ldr .W64 .X64 false .x4 (.Offset .sp 64)]
def store : List Instr := [
  .str .X64 .x3 (.Offset .x4 0),.moveWide .W64 .MOVZ .x10 37160 0,
  .addSubShift .W64 .ADD .x10 .x10 .x3 .LSL 5,.str .X64 .x10 (.Offset .x4 8)]
def arrange : List Instr := [move .x9 .x0,move .x0 .x1,move .x1 .x2,move .x2 .x4,
  .addSubImm .W64 .ADD .x3 .x4 8 false,move .x4 .x9]
def ops (l : Linear) := fetch l ++ store ++ arrange

def checked (p : Placement) (l : Linear) :=
  checkStraightLine (Calls.program p) (offset l) (ops l)

theorem linked (l : Linear) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checked p l = true ∧ call l ∈ arm64Calls := by
  have all : arm64ShaCalls.all (fun q => checked q l) = true := by cases l <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases l <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs
