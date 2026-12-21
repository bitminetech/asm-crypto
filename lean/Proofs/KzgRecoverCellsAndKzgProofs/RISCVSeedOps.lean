import Proofs.KzgRecoverCellsAndKzgProofs.RISCVWordOps
import Proofs.KzgRecoverCellsAndKzgProofs.Transfer

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.SeedLoop
open Crypto.Baseline (Address)

inductive Site where
  | one

def Site.loop (_a : Site) : Nat := 402

def Site.after (a : Site) : Address := BitVec.ofNat 64 a.loop + 18#64

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins add)

def iteration : List Op :=
  [ins (.load .double 28 29 0),ins (.store .double 28 30 0),
    add 29 29 8 2,add 30 30 8 2,add 7 7 (-1) 2,ins (.branch .ne 7 0 (-14))]

def checked (b : Site) :=
  Placed.checkFragment .recover b.loop (iteration.map lower)

theorem linked (b : Site) : checked b = true := by
  cases b; decide +kernel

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.SeedLoop
