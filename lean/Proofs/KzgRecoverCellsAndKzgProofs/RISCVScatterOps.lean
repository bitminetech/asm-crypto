import Proofs.KzgRecoverCellsAndKzgProofs.RISCVMoveLoop
import Proofs.KzgRecoverCellsAndKzgProofs.ScatterWrite

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scatter

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants observations)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.BlsXmd.RISCV64 (br)
open Blocks (Context Installed Path lower)
open Crypto.BlsXmd.RISCV64 (ins li add)

inductive Block where
  | init | test | lookup | args | back

def offset : Block → Nat
  | .init => 226
  | .test => 228
  | .lookup => 232
  | .args => 242
  | .back => 276

def code : Block → List Op
  | .init => [li 24 0]
  | .test => [br .geu 24 23 52]
  | .lookup => [ins (.slli 6 24 3),ins (.add 6 6 18) 2,ins (.load .double 6 6 0)]
  | .args => [ins (.slli 6 6 11) 2,ins (.add 13 26 6),ins (.slli 6 24 11),
    ins (.add 14 20 6),li 15 1,ins (.slli 15 15 11) 2]
  | .back => [add 24 24 1 2,ins (.jump (-50)) 2]

def checked (k : Block) :=
  Placed.checkFragment .recover (offset k) ((code k).map lower)

theorem linked (k : Block) : checked k = true := by
  cases k
  all_goals decide +kernel

def Grants (_c : Context) (b : Block) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants ((code b).map lower) s

theorem replay {c : Context} (b : Block) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (observations (code b) s) (execute (code b) s) := by
  have path := Placed.fragment_replay (off := offset b) (ops := (code b).map lower)
    (linked b) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scatter
