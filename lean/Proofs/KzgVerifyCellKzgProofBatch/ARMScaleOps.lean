import Proofs.KzgVerifyCellKzgProofBatch.ScaleAdvance
import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationRetain
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.BlsFp12Conjugate.ARM64 (move)

inductive Child where
  | pow | mul

def call : Child → CellRoutine.Call
  | .pow => ⟨1376,"crypto_kzg_fr_pow",-11824⟩
  | .mul => ⟨1400,"crypto_kzg_fr_mul",-12992⟩

inductive Block where
  | init | test | power | mul | back

def offset : Block → Nat
  | .init => 1328
  | .test => 1352
  | .power => 1360
  | .mul => 1380
  | .back => 1404

def code : Block → List Instr
  | .init => [.addSubImm .W64 .ADD .x28 .x24 64 true,.addSubImm .W64 .ADD .x28 .x28 32 false,
    .moveWide .W64 .MOVZ .x9 64 0,.stp .W64 .x9 .xzr (.Offset .x28 32),
    .stp .W64 .xzr .xzr (.Offset .x28 48),.moveWide .W64 .MOVZ .x27 0 0]
  | .test => [.addSubShift .W64 .SUBS .xzr .x27 .x26 .LSL 0,.bCond .CS 56]
  | .power => [move .x2 .x28,.ldr .W64 .X64 false .x9 (.Offset .sp 56),
    .addSubShift .W64 .ADD .x0 .x9 .x27 .LSL 5,.addSubImm .W64 .ADD .x1 .x28 32 false]
  | .mul => [.ldr .W64 .X64 false .x9 (.Offset .sp 64),
    .addSubShift .W64 .ADD .x2 .x9 .x27 .LSL 5,.ldr .W64 .X64 false .x9 (.Offset .sp 40),
    .addSubShift .W64 .ADD .x0 .x9 .x27 .LSL 5,move .x1 .x28]
  | .back => [.addSubImm .W64 .ADD .x27 .x27 1 false,.b (-56#64)]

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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
