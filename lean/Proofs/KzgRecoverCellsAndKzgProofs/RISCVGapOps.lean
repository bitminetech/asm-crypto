import Proofs.KzgRecoverCellsAndKzgProofs.RISCVScatterPlan
import Proofs.KzgRecoverCellsAndKzgProofs.GapMemory

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants observations)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.BlsXmd.RISCV64 (br)
open Blocks (Context Installed Path lower)
open Crypto.BlsXmd.RISCV64 (ins li add lift)

inductive Block where
  | init | reset | test | find | back | save | next

def offset : Block → Nat
  | .init => 322
  | .reset => 332
  | .test => 334
  | .find => 338
  | .back => 352
  | .save => 356
  | .next => 368

def code : Block → List Op
  | .init => [lift (.lui 27 1581056),ins (.add 27 27 20) 2,li 13 0,li 8 0]
  | .reset => [li 14 0]
  | .test => [br .geu 14 23 22]
  | .find => [ins (.slli 6 14 3),ins (.add 6 6 18) 2,ins (.load .double 6 6 0),br .eq 6 13 20]
  | .back => [add 14 14 1 2,ins (.jump (-20)) 2]
  | .save => [ins (.slli 6 8 3),ins (.add 6 6 27) 2,ins (.store .double 13 6 0),add 8 8 1 2]
  | .next => [add 13 13 1 2,li 5 128 4,br .ltu 13 5 (-42)]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
