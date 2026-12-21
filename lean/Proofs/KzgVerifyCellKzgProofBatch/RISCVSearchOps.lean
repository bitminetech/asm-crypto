import Proofs.KzgVerifyCellKzgProofBatch.RISCVKeyProbe

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 34000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search.Block
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants runDecoded)
open Crypto.RISCV64 (CPU Reg)

inductive Part where
  | reset | test | fetch | advance | insert | publish

def offset : Part → Nat
  | .reset => 250
  | .test => 252
  | .fetch => 260
  | .advance => 308
  | .insert => 316
  | .publish => 334

def load (r : Reg) (d : BitVec 64) := scalar (.load .double r 2 d) 2

def ops : Part → List Op
  | .reset => [scalar (.store .double 0 2 96) 2]
  | .test => [load 17 96,load 6 88,scalar (.branch .geu 17 6 60) 4]
  | .fetch => [load 15 0,scalar (.slli 16 17 3) 4,scalar (.add 15 15 16) 2,
      scalar (.load .double 15 15 0) 2]
  | .advance => [load 17 96,scalar (.addi 17 17 1) 2,
      scalar (.store .double 17 2 96) 2,scalar (.jump (-62#64)) 2]
  | .insert => [load 15 0,scalar (.slli 16 17 3) 4,scalar (.add 15 15 16) 2,
      scalar (.store .double 26 15 0) 4,scalar (.addi 16 17 1) 4,scalar (.store .double 16 2 88) 2]
  | .publish => [load 17 96,load 15 8,scalar (.slli 16 25 3) 4,scalar (.add 15 15 16) 2,
      scalar (.store .double 17 15 0) 4]

theorem linked (p : Part) :
    Placed.checkFragment .verify (offset p) (ops p) = true := by
  cases p <;> decide +kernel

def Grants (_c : Context) (p : Part) (s : CPU) :=
  DataGrants (ops p) s

theorem replay {c : Context} (p : Part) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset p))
    (image : Installed c s) (access : Grants c p s) :
    Path c s (observations (ops p) s) (runDecoded (ops p) s) := by
  exact Placed.fragment_replay (off := offset p) (ops := ops p)
    (linked p) pc image.1 image.2 access

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search.Block
