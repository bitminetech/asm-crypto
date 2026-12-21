import Proofs.KzgRecoverCellsAndKzgProofs.RISCVZeroLoop

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add lift)

def code : Site → List Op
  | .extended => [lift (.lui 26 262144),ins (.add 26 26 20) 2,mov 13 26,lift (.lui 15 262144)]
  | .coefficients => [lift (.lui 5 786432),ins (.add 25 20 5),mov 13 25,lift (.lui 15 262144)]

def setupCheck (b : Site) :=
  Placed.checkFragment .recover b.start ((code b).map lower)

theorem setupLinked (b : Site) : setupCheck b = true := by
  cases b <;> decide +kernel

def SetupGrants (_c : Context) (b : Site) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants ((code b).map lower) s

theorem setupReplay {c : Context} (b : Site) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 b.start)
    (image : Installed c s) (grants : SetupGrants c b s) :
    Path c s (observations (code b) s) (execute (code b) s) := by
  have path := Placed.fragment_replay (off := b.start) (ops := (code b).map lower)
    (setupLinked b) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms setupLinked
#print axioms setupReplay
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
