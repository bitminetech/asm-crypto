import Proofs.KzgRecoverCellsAndKzgProofs.ARMProductCopyLoop

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)
open Blocks (Context Installed Path)

open Pointwise (Stage)

inductive Block where
  | init | prepare | next

def offset (p : Stage) : Block → Nat
  | .init => match p with | .times => 772 | .quotient => 952
  | .prepare => match p with | .times => 800 | .quotient => 980
  | .next => match p with | .times => 836 | .quotient => 1016

def code (p : Stage) : Block → List Instr
  | .init => [.addSubImm .W64 .ADD (match p with | .times => .x26 | .quotient => .x27) .x22
    (match p with | .times => 64 | .quotient => 320) true,.moveWide .W64 .MOVZ .x25 0 0]
  | .prepare => [.addSubShift .W64 .ADD .x9 .x26 .x25 .LSL 5,.addSubImm .W64 .ADD .x10 .x22 386 true,
    .addSubImm .W64 .ADD .x10 .x10 1056 false,.addSubImm .W64 .ADD .x11 .x10 0 false,
    .addSubImm .W64 .ADD .x12 .x9 0 false]
  | .next => [.addSubImm .W64 .ADD .x25 .x25 1 false,
    .addSubImm .W64 .SUBS .xzr .x25 2 true,.bCond .CC (-64#64)]

def checked (p : Stage) (k : Block) :=
  checkStraightLine (Calls.program .recover) (offset p k) (code p k)

theorem linked (p : Stage) (k : Block) : checked p k = true := by
  cases p <;> cases k
  all_goals decide +kernel

def Grants (_c : Context) (p : Stage) (b : Block) (s : State) :=
  (runDecoded (code p b) s).status = .Running

theorem replay {c : Context} (p : Stage) (b : Block) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset p b))
    (image : Installed c s) (grants : Grants c p b s) :
    Path c s (decodedEvents (code p b) s) (runDecoded (code p b) s) := by
  exact Placed.sequence (instructions := code p b) (start := offset p b) (linked p b) pc image grants

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
