import Proofs.KzgRecoverCellsAndKzgProofs.RISCVZeroDone
import Proofs.KzgRecoverCellsAndKzgProofs.Transfer

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Move
open Crypto.Baseline (Address)

inductive Site where
  | cell | forward | shifted | coefficient

def Site.loop : Site → Nat
  | .cell => 260
  | .forward => 742
  | .shifted => 922
  | .coefficient => 706

def Site.after (a : Site) : Address := BitVec.ofNat 64 a.loop + 16#64

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add)

def iteration : List Op :=
  [ins (.load .double 5 14 0),ins (.store .double 5 13 0),
    add 14 14 8 2,add 13 13 8 2,add 15 15 (-8) 2,ins (.branch .ne 15 0 (-14)) 2]

def checked (b : Site) :=
  Placed.checkFragment .recover b.loop (iteration.map lower)

theorem linked (b : Site) : checked b = true := by
  cases b <;> decide +kernel

def Grants (_c : Context) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants (iteration.map lower) s

theorem replay {c : Context} (b : Site) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 b.loop)
    (image : Installed c s) (grants : Grants c s) :
    Path c s (observations iteration s) (execute iteration s) := by
  have path := Placed.fragment_replay (off := b.loop) (ops := iteration.map lower)
    (linked b) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Move
