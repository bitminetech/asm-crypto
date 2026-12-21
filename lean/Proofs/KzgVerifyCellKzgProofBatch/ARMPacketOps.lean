import Proofs.KzgVerifyCellKzgProofBatch.PacketTail
import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleKeep
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.BlsFp12Conjugate.ARM64 (move)

inductive Child where
  | flip | subtract | sum | twist | check

def call : Child → CellRoutine.Call
  | .flip => ⟨1760,"crypto_bls_g1_neg",-47392⟩
  | .subtract => ⟨1780,"crypto_bls_g1_add",-49680⟩
  | .sum => ⟨1800,"crypto_bls_g1_add",-49680⟩
  | .twist => ⟨1812,"crypto_bls_g2_neg",-35568⟩
  | .check => ⟨1832,"crypto_bls_pairing_check",-16544⟩

inductive Block where
  | count | first | power | flip | subtract | sum | twist | check

def offset : Block → Nat
  | .count => 1480
  | .first => 1496
  | .power => 1584
  | .flip => 1748
  | .subtract => 1764
  | .sum => 1784
  | .twist => 1804
  | .check => 1816

def code : Block → List Instr
  | .count => [.addSubImm .W64 .ADD .x28 .x24 65 true,.addSubImm .W64 .ADD .x28 .x28 2752 false,
    .moveWide .W64 .MOVZ .x9 2 0,.str .X64 .x9 (.Offset .x28 0)]
  | .first => [.addSubImm .W64 .ADD .x9 .x24 65 true,.addSubImm .W64 .ADD .x9 .x9 2176 false,
    .addSubImm .W64 .ADD .x11 .x9 0 false,.addSubImm .W64 .ADD .x12 .x28 8 false]
  | .power => [.addSubImm .W64 .ADD .x9 .x19 288 true,.addSubImm .W64 .ADD .x9 .x9 4 true,
    .addSubImm .W64 .ADD .x9 .x9 2048 false,.addSubImm .W64 .ADD .x11 .x9 0 false,
    .addSubImm .W64 .ADD .x12 .x28 152 false]
  | .flip => [.addSubImm .W64 .ADD .x0 .x24 65 true,.addSubImm .W64 .ADD .x0 .x0 2464 false,
    .addSubImm .W64 .ADD .x1 .x28 584 false]
  | .subtract => [.addSubImm .W64 .ADD .x0 .x24 65 true,.addSubImm .W64 .ADD .x0 .x0 2320 false,
    .addSubImm .W64 .ADD .x1 .x28 584 false,.addSubImm .W64 .ADD .x2 .x28 728 false]
  | .sum => [.addSubImm .W64 .ADD .x0 .x28 728 false,.addSubImm .W64 .ADD .x1 .x24 65 true,
    .addSubImm .W64 .ADD .x1 .x1 2608 false,.addSubImm .W64 .ADD .x2 .x28 440 false]
  | .twist => [.addSubImm .W64 .ADD .x1 .x28 584 false,.addSubImm .W64 .ADD .x0 .x19 288 true]
  | .check => [move .x0 .x28,.addSubImm .W64 .ADD .x1 .x24 65 true,
    .addSubImm .W64 .ADD .x1 .x1 3624 false,move .x2 .x25]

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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
