import Proofs.KzgRecoverCellsAndKzgProofs.RISCVWordLoop
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSeedLoop

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants observations)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.BlsXmd.RISCV64 (br)
open Blocks (Context Installed Path lower)
open Crypto.BlsXmd.RISCV64 (ins li add lift)

open Crypto.BlsXmd.RISCV64 (mov)

inductive Block where
  | seed | zero | test | load | select | lead | count | advance

def offset : Block → Nat
  | .seed => 378
  | .zero => 420
  | .test => 424
  | .load => 430
  | .select => 462
  | .lead => 504
  | .count => 538
  | .advance => 648

def code : Block → List Op
  | .seed => [lift (.lui 5 1576960),ins (.add 24 20 5),ins (.auipc 29 (-8192#64)),
    add 29 29 934,add 29 29 40,mov 30 24,li 7 4]
  | .zero => [li 17 0,ins (.store .double 17 2 0) 2]
  | .test => [ins (.load .double 17 2 0) 2,br .geu 17 8 230]
  | .load => [ins (.slli 6 17 3),ins (.add 6 6 27) 2,ins (.load .double 12 6 0),li 13 7,li 14 0]
  | .select => [ins (.slli 14 14 5) 2,lift (.lui 5 1572864),ins (.add 14 14 5) 2,
    ins (.add 14 14 20) 2,lift (.lui 19 1581056),add 19 19 1024,ins (.add 13 20 19),li 15 32 4]
  | .lead => [ins (.load .double 17 2 0) 2,ins (.slli 6 17 5),ins (.add 14 24 6),add 13 14 32,li 15 32 4]
  | .count => [ins (.load .double 25 2 0) 2]
  | .advance => [ins (.load .double 17 2 0) 2,add 17 17 1 2,ins (.store .double 17 2 0) 2,ins (.jump (-230)) 2]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
