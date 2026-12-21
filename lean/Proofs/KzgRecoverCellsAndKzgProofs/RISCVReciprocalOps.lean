import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCosetPlan
import Proofs.KzgRecoverCellsAndKzgProofs.Transforms
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add lift)

def call : CellRoutine.Call :=
  ⟨982,"crypto_kzg_batch_inverse",-352⟩

def offset : Nat := 962

def code : List Op :=
  [lift (.lui 5 1310720),ins (.add 25 20 5),mov 12 25,mov 10 24,
    ins (.auipc 11 (-12288#64)),add 11 11 210]

def checked :=
  Placed.checkFragment .recover (offset) ((code).map lower)

theorem linked : checked = true := by
  decide +kernel

theorem member : call ∈ Calls.calls .recover := by
  decide +kernel

def Grants (_c : Context) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants ((code).map lower) s

theorem replay {c : Context} (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset))
    (image : Installed c s) (grants : Grants c  s) :
    Path c s (observations (code) s) (execute (code) s) := by
  have path := Placed.fragment_replay (off := offset) (ops := (code).map lower)
    (linked) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting
