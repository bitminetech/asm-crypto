import Proofs.KzgRecoverCellsAndKzgProofs.RISCVTransformRun
import Proofs.KzgVerifyCellKzgProofBatch.TotalClear

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
open Crypto.Baseline (Address)

inductive Site where
  | extended | coefficients

def Site.start : Site → Nat
  | .extended => 204
  | .coefficients => 656

def Site.loop : Site → Nat
  | .extended => 216
  | .coefficients => 670

def Site.after (a : Site) : Address := BitVec.ofNat 64 a.loop + 10#64

def Site.area : Site → Arena.Area
  | .extended => .extended
  | .coefficients => .coefficients


open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add)

def iteration : List Op :=
  [ins (.store .double 0 13 0),add 13 13 8 2,add 15 15 (-8) 2,
    ins (.branch .ne 15 0 (-8)) 2]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
