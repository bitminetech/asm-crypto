import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFieldNeg
import Proofs.KzgRecoverCellsAndKzgProofs.ShortProduct

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add lift)

inductive Step where
  | mul | sub | last | neg

def call : Step → CellRoutine.Call
  | .mul => ⟨574,"crypto_kzg_fr_mul",-26336⟩
  | .sub => ⟨600,"crypto_kzg_fr_sub",-24784⟩
  | .last => ⟨626,"crypto_kzg_fr_mul",-26336⟩
  | .neg => ⟨644,"crypto_kzg_fr_neg",-24544⟩

def offset : Step → Nat
  | .mul => 544
  | .sub => 578
  | .last => 608
  | .neg => 630

def code : Step → List Op
  | .mul => [lift (.lui 5 1581056),add 5 5 1088,ins (.add 12 20 5),ins (.slli 10 25 5),
    ins (.add 10 10 24) 2,lift (.lui 5 1581056),add 5 5 1024,ins (.add 11 20 5)]
  | .sub => [ins (.slli 12 25 5),ins (.add 12 12 24) 2,add 10 12 (-32),
    lift (.lui 5 1581056),add 5 5 1088,ins (.add 11 20 5)]
  | .last => [mov 10 24,ins (.add 11 20 19),lift (.lui 5 1581056),add 5 5 1088,ins (.add 12 20 5)]
  | .neg => [lift (.lui 5 1581056),add 5 5 1088,ins (.add 10 20 5),mov 11 24]

def checked (b : Step) :=
  Placed.checkFragment .recover (offset b) ((code b).map lower)

theorem linked (b : Step) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Step) : call b ∈ Calls.calls .recover := by
  cases b <;> decide +kernel

def Grants (_c : Context) (b : Step) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants ((code b).map lower) s

theorem replay {c : Context} (b : Step) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (observations (code b) s) (execute (code b) s) := by
  have path := Placed.fragment_replay (off := offset b) (ops := (code b).map lower)
    (linked b) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
