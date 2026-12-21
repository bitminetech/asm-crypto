import Proofs.KzgRecoverCellsAndKzgProofs.ARMStrideWipe

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)
open Blocks (Context Installed Path)

open Crypto.BlsFp12Conjugate.ARM64 (move)

inductive Block where
  | init | test | args | back

def offset : Block → Nat
  | .init => 676
  | .test => 680
  | .args => 688
  | .back => 712

def code : Block → List Instr
  | .init => [.moveWide .W64 .MOVZ .x9 0 0]
  | .test => [.addSubShift .W64 .SUBS .xzr .x9 .x26 .LSL 0,.bCond .HI 36]
  | .args => [.addSubShift .W64 .ADD .x10 .x28 .x9 .LSL 5,
    .addSubShift .W64 .ADD .x11 .x27 .x9 .LSL 11]
  | .back => [.addSubImm .W64 .ADD .x9 .x9 1 false,.b (-36#64)]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
