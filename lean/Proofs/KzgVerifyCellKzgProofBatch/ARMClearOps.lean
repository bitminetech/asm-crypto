import Proofs.KzgVerifyCellKzgProofBatch.TotalClear
import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationJourney
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

inductive Block where
  | setup | iter | index

def offset : Block → Nat
  | .setup => 836
  | .iter => 852
  | .index => 864

def code : Block → List Instr
  | .setup => [.ldr .W64 .X64 false .x9 (.Offset .sp 88),
    .ldr .W64 .X64 false .x0 (.Offset .sp 48),.bitfield .W64 .UBFM .x9 .x9 59 58,
    .cbz .W64 false .x9 16]
  | .iter => [.str .X64 .xzr (.PostIndex .x0 8),.addSubImm .W64 .SUBS .x9 .x9 8 false,
    .bCond .NE (-8#64)]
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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
