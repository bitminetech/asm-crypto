import Proofs.KzgVerifyCellKzgProofBatch.ARMKeyProbe

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 34000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search.Block
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

inductive Part where
  | reset | test | fetch | advance | insert | publish

def offset : Part → Nat
  | .reset => 336
  | .test => 340
  | .fetch => 356
  | .advance => 456
  | .insert => 472
  | .publish => 488

def load (r : Reg) (d : BitVec 64) : Instr := .ldr .W64 .X64 false r (.Offset .sp d)

def ops : Part → List Instr
  | .reset => [.str .X64 .xzr (.Offset .sp 96)]
  | .test => [load .x13 96,load .x9 88,.addSubShift .W64 .SUBS .xzr .x13 .x9 .LSL 0,.bCond .CS 120]
  | .fetch => [load .x10 0,.ldr .W64 .X64 false .x10 (.RegOffset .x10 .x13 .UXTX 3)]
  | .advance => [load .x13 96,addImm .x13 .x13 1,.str .X64 .x13 (.Offset .sp 96),.b (-128#64)]
  | .insert => [load .x10 0,.str .X64 .x28 (.RegOffset .x10 .x13 .UXTX 3),
      addImm .x9 .x13 1,.str .X64 .x9 (.Offset .sp 88)]
  | .publish => [load .x13 96,load .x10 8,.str .X64 .x13 (.RegOffset .x10 .x27 .UXTX 3)]

theorem linked (p : Part) :
    checkStraightLine (Calls.program .verify) (offset p) (ops p) = true := by
  cases p <;> decide +kernel

def Grants (_c : Context) (p : Part) (s : State) :=
  (runDecoded (ops p) s).status = .Running

theorem replay {c : Context} (p : Part) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset p))
    (image : Installed c s) (access : Grants c p s) :
    Path c s (decodedEvents (ops p) s) (runDecoded (ops p) s) := by
  exact Placed.sequence (instructions := ops p) (start := offset p) (linked p) pc image access

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search.Block
