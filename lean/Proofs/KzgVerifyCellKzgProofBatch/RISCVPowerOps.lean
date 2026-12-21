import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerStart

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add)

def call : CellRoutine.Call := ⟨596,"crypto_kzg_fr_mul",-13808⟩

inductive Block where
  | status | empty | seed | copy | init | test | args | back

def offset : Block → Nat
  | .status => 528
  | .empty => 532
  | .seed => 536
  | .copy => 554
  | .init => 572
  | .test => 574
  | .args => 578
  | .back => 600

def code : Block → List Op
  | .status => [br .ne 10 0 808]
  | .empty => [br .eq 24 0 72]
  | .seed => [ins (.load .double 26 2 40) 2,ins (.auipc 29 4096),add 29 29 1022,
    add 29 29 40,mov 30 26,li 7 4]
  | .copy => [ins (.load .double 28 29 0),ins (.store .double 28 30 0),
    add 29 29 8 2,add 30 30 8 2,add 7 7 (-1) 2,br .ne 7 0 (-14)]
  | .init => [li 25 1]
  | .test => [br .geu 25 24 30]
  | .args => [ins (.slli 12 25 5),ins (.add 12 12 26) 2,add 10 12 (-32),
    Crypto.BlsXmd.RISCV64.lift (.lui 5 262144),ins (.add 11 22 5)]
  | .back => [add 25 25 1 2,ins (.jump (-28)) 2]

def checked (b : Block) :=
  Placed.checkFragment .verify (offset b) ((code b).map lower)

theorem linked (b : Block) : checked b = true := by
  cases b <;> decide +kernel

theorem member : call ∈ Calls.calls .verify := by
  decide +kernel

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
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
