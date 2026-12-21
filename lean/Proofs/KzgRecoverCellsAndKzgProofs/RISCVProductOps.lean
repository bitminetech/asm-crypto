import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSpectralPlan
import Proofs.KzgRecoverCellsAndKzgProofs.PointwiseWrite

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Products

open Pointwise (Stage)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add lift)

def call : Stage → CellRoutine.Call
  | .times => ⟨814,"crypto_kzg_fr_mul",-26336⟩
  | .quotient => ⟨1012,"crypto_kzg_fr_mul",-26336⟩

def offset : Stage → Nat
  | .times => 790
  | .quotient => 988

def code : Stage → List Op
  | .times => [ins (.slli 6 27 5),ins (.add 10 24 6),ins (.add 11 26 6),
    lift (.lui 5 1581056),add 5 5 1088,ins (.add 12 20 5)]
  | .quotient => [ins (.slli 6 27 5),ins (.add 10 26 6),ins (.add 11 25 6),
    lift (.lui 5 1581056),add 5 5 1088,ins (.add 12 20 5)]

def checked (b : Stage) :=
  Placed.checkFragment .recover (offset b) ((code b).map lower)

theorem linked (b : Stage) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Stage) : call b ∈ Calls.calls .recover := by
  cases b <;> decide +kernel

def Grants (_c : Context) (b : Stage) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants ((code b).map lower) s

theorem replay {c : Context} (b : Stage) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (observations (code b) s) (execute (code b) s) := by
  have path := Placed.fragment_replay (off := offset b) (ops := (code b).map lower)
    (linked b) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Products
