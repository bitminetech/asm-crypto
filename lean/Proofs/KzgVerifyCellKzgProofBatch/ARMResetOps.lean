import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftPair
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

inductive Block where
  | setup | iter | index

def offset : Block → Nat
  | .setup => 1096
  | .iter => 1112
  | .index => 1124

def code : Block → List Instr
  | .setup => [.addSubImm .W64 .ADD .x28 .x24 64 true,.addSubImm .W64 .ADD .x28 .x28 96 false,
    .logicalShift .W64 .ORR .x9 .xzr .x28 .LSL 0,.moveWide .W64 .MOVZ .x10 128 0]
  | .iter => [.stp .W64 .xzr .xzr (.PostIndex .x9 16),.addSubImm .W64 .SUB .x10 .x10 1 false,
    .cbz .W64 true .x10 (-8#64)]
  | .index => [.moveWide .W64 .MOVZ .x27 0 0]

def checked (b : Block) :=
  checkStraightLine (Calls.program .verify) (offset b) (code b)

theorem linked (b : Block) : checked b = true := by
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
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset
