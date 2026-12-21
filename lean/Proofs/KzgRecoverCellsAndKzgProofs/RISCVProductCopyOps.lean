import Proofs.KzgRecoverCellsAndKzgProofs.RISCVProductWrite

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.ProductCopy
open Pointwise (Stage)
open Crypto.Baseline (Address)

open SeedLoop (iteration Grants)

def loop : Stage → Nat
  | .times => 840
  | .quotient => 1038

def after (b : Stage) : Address := BitVec.ofNat 64 (loop b) + 18#64

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins add)

def checked (b : Stage) :=
  Placed.checkFragment .recover (loop b) (iteration.map lower)

theorem linked (b : Stage) : checked b = true := by
  cases b <;> decide +kernel

theorem replay {c : Context} (b : Stage) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (loop b))
    (image : Installed c s) (grants : Grants c s) :
    Path c s (observations iteration s) (execute iteration s) := by
  have path := Placed.fragment_replay (off := (loop b)) (ops := iteration.map lower)
    (linked b) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.ProductCopy
