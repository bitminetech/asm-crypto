import Proofs.KzgVerifyCellKzgProofBatch.InterpolationStep
import Proofs.KzgVerifyCellKzgProofBatch.ARMInterpolationRun
import Proofs.KzgVerifyCellKzgProofBatch.ARMResetPair
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

inductive Child where
  | interpolate | mul | add

def call : Child → CellRoutine.Call
  | .interpolate => ⟨1160,"crypto_kzg_interpolate",14944⟩
  | .mul => ⟨1192,"crypto_kzg_fr_mul",-12992⟩
  | .add => ⟨1212,"crypto_kzg_fr_add",-12112⟩

inductive Block where
  | test | args | init | product | total | copy | next | back

def offset : Block → Nat
  | .test => 1128
  | .args => 1136
  | .init => 1164
  | .product => 1168
  | .total => 1196
  | .copy => 1216
  | .next => 1240
  | .back => 1252

def code : Block → List Instr
  | .test => [.addSubShift .W64 .SUBS .xzr .x27 .x26 .LSL 0,.bCond .CS 128]
  | .args => [.ldr .W64 .X64 false .x9 (.Offset .sp 56),
    .addSubShift .W64 .ADD .x1 .x9 .x27 .LSL 5,.ldr .W64 .X64 false .x9 (.Offset .sp 32),
    .addSubShift .W64 .ADD .x0 .x9 .x27 .LSL 11,.str .X64 .x0 (.Offset .sp 104),
    .addSubImm .W64 .ADD .x2 .x28 1 true]
  | .init => [.moveWide .W64 .MOVZ .x13 0 0]
  | .product => [.ldr .W64 .X64 false .x0 (.Offset .sp 104),
    .addSubShift .W64 .ADD .x0 .x0 .x13 .LSL 5,.ldr .W64 .X64 false .x9 (.Offset .sp 40),
    .addSubShift .W64 .ADD .x1 .x9 .x27 .LSL 5,.addSubImm .W64 .SUB .x2 .x28 64 false,
    .str .X64 .x13 (.Offset .sp 96)]
  | .total => [.ldr .W64 .X64 false .x13 (.Offset .sp 96),
    .addSubShift .W64 .ADD .x0 .x28 .x13 .LSL 5,.addSubImm .W64 .SUB .x1 .x28 64 false,
    .addSubImm .W64 .ADD .x2 .sp 112 false]
  | .copy => [.ldr .W64 .X64 false .x13 (.Offset .sp 96),
    .addSubShift .W64 .ADD .x14 .x28 .x13 .LSL 5,.ldp .W64 false .x9 .x10 (.Offset .sp 112),
    .ldp .W64 false .x11 .x12 (.Offset .sp 128),.stp .W64 .x9 .x10 (.Offset .x14 0),
    .stp .W64 .x11 .x12 (.Offset .x14 16)]
  | .next => [.addSubImm .W64 .ADD .x13 .x13 1 false,
    .addSubImm .W64 .SUBS .xzr .x13 64 false,.bCond .CC (-80#64)]
  | .back => [.addSubImm .W64 .ADD .x27 .x27 1 false,.b (-128#64)]

def checked (b : Block) :=
  checkStraightLine (Calls.program .verify) (offset b) (code b)

theorem linked (b : Block) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Child) : call b ∈ Calls.calls .verify := by
  cases b <;> decide +kernel

def Grants (_c : Context) (b : Block) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Block) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b)
    (linked b) pc image grants

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
