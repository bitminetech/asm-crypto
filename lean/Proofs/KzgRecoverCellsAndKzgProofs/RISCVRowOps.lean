import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOrderGate
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVParseSite
import Proofs.KzgRecoverCellsAndKzgProofs.CellValues

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants observations)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.BlsXmd.RISCV64 (br)
open Blocks (Context Installed Path lower)
open Crypto.BlsXmd.RISCV64 (ins li add)

inductive Block where
  | init | test | args | result | back

def offset : Block → Nat
  | .init => 142
  | .test => 144
  | .args => 148
  | .result => 172
  | .back => 176

def code : Block → List Op
  | .init => [li 24 0]
  | .test => [br .geu 24 23 36]
  | .args => [ins (.slli 6 24 11),ins (.add 12 20 6),ins (.add 10 19 6),
    ins (.auipc 11 (-12288#64)),add 11 11 1000]
  | .result => [br .ne 10 0 932]
  | .back => [add 24 24 1 2,ins (.jump (-34)) 2]

def call : Crypto.Kzg.BatchImages.CellRoutine.Call := ⟨168,"crypto_kzg_blob_to_poly",-21536⟩

theorem member : call ∈ Calls.calls .recover := by
  decide +kernel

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

#print axioms member
#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
