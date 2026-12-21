import Proofs.KzgVerifyCellKzgProofBatch.RISCVClearJourney

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add)

def call : CellRoutine.Call := ⟨702,"crypto_kzg_fr_add",-12576⟩

inductive Block where
  | test | lookup | args | copy | back

def offset : Block → Nat
  | .test => 668
  | .lookup => 672
  | .args => 684
  | .copy => 706
  | .back => 724

def code : Block → List Op
  | .test => [br .geu 25 24 60]
  | .lookup => [ins (.load .double 6 2 8) 2,ins (.slli 7 25 3),ins (.add 6 6 7) 2,
    ins (.load .double 6 6 0)]
  | .args => [ins (.slli 6 6 5) 2,ins (.load .double 27 2 48) 2,ins (.add 27 27 6) 2,
    mov 10 27,ins (.slli 7 25 5),ins (.load .double 11 2 40) 2,
    ins (.add 11 11 7) 2,add 12 2 112 2]
  | .copy => [mov 11 27,ins (.load .double 10 2 112) 2,ins (.store .double 10 11 0) 2,
    ins (.load .double 10 2 120) 2,ins (.store .double 10 11 8) 2,
    ins (.load .double 10 2 128) 2,ins (.store .double 10 11 16) 2,
    ins (.load .double 10 2 136) 2,ins (.store .double 10 11 24) 2]
  | .back => [add 25 25 1 2,ins (.jump (-58)) 2]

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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
