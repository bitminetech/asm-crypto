import Proofs.KzgRecoverCellsAndKzgProofs.RISCVScreen
import Proofs.KzgRecoverCellsAndKzgProofs.Outcome

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants observations)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.BlsXmd.RISCV64 (br)
open Blocks (Context Installed Path lower)
open Crypto.BlsXmd.RISCV64 (ins li add)

inductive Block where
  | init | test | compare | back | reject

def offset : Block → Nat
  | .init => 114
  | .test => 116
  | .compare => 120
  | .back => 138
  | .reject => 1234

def code : Block → List Op
  | .init => [li 5 1]
  | .test => [br .geu 5 23 26]
  | .compare => [ins (.slli 6 5 3),ins (.add 6 6 18) 2,
    ins (.load .double 7 6 (-8)),ins (.load .double 28 6 0),br .geu 7 28 1100]
  | .back => [add 5 5 1 2,ins (.jump (-24)) 2]
  | .reject => [li 10 18,ins (.jump (-132#64)) 2]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
