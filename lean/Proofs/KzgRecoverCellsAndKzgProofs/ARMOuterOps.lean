import Proofs.KzgRecoverCellsAndKzgProofs.ARMWordLoop
import Proofs.KzgRecoverCellsAndKzgProofs.ShortCopy

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)
open Blocks (Context Installed Path)

open Crypto.BlsFp12Conjugate.ARM64 (move)

inductive Block where
  | seed | zero | test | load | select | lead | count | advance

def offset : Block → Nat
  | .seed => 412
  | .zero => 452
  | .test => 456
  | .load => 472
  | .select => 484
  | .lead => 524
  | .count => 552
  | .advance => 644

def code : Block → List Instr
  | .seed => [.addSubImm .W64 .ADD .x10 .x22 386 true,.str .X64 .x15 (.Offset .x10 1016),
    .addSubImm .W64 .ADD .x28 .x22 385 true,.adr false .x11 5376,
    .addSubImm .W64 .ADD .x11 .x11 40 false,.addSubImm .W64 .ADD .x12 .x28 0 false]
  | .zero => [.moveWide .W64 .MOVZ .x26 0 0]
  | .test => [.addSubImm .W64 .ADD .x10 .x22 386 true,.ldr .W64 .X64 false .x15 (.Offset .x10 1016),
    .addSubShift .W64 .SUBS .xzr .x26 .x15 .LSL 0,.bCond .CS 184]
  | .load => [.ldr .W64 .X64 false .x9 (.RegOffset .x10 .x26 .UXTX 3)]
  | .select => [.addSubImm .W64 .ADD .x10 .x22 384 true,.addSubShift .W64 .ADD .x9 .x10 .x9 .LSL 5,
    .addSubImm .W64 .ADD .x21 .x22 386 true,.addSubImm .W64 .ADD .x21 .x21 1024 false,
    .addSubImm .W64 .ADD .x11 .x9 0 false,.addSubImm .W64 .ADD .x12 .x21 0 false]
  | .lead => [.addSubShift .W64 .ADD .x9 .x28 .x26 .LSL 5,
    .addSubImm .W64 .ADD .x11 .x9 0 false,.addSubImm .W64 .ADD .x12 .x9 32 false]
  | .count => [move .x27 .x26]
  | .advance => [.addSubImm .W64 .ADD .x26 .x26 1 false,.b (-192#64)]

def checked (k : Block) :=
  checkStraightLine (Calls.program .recover) (offset k) (code k)

theorem linked (k : Block) : checked k = true := by
  cases k
  all_goals decide +kernel

def Grants (_c : Context) (b : Block) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Block) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b) (linked b) pc image grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
