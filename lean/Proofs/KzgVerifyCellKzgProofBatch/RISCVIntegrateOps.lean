import Proofs.KzgVerifyCellKzgProofBatch.InterpolationStep
import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationRun
import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetPair

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add)

inductive Child where
  | interpolate | mul | add

def call : Child → CellRoutine.Call
  | .interpolate => ⟨906,"crypto_kzg_interpolate",-160⟩
  | .mul => ⟨930,"crypto_kzg_fr_mul",-13808⟩
  | .add => ⟨946,"crypto_kzg_fr_add",-12576⟩

inductive Block where
  | test | args | init | product | total | copy | next | back

def offset : Block → Nat
  | .test => 878
  | .args => 882
  | .init => 910
  | .product => 912
  | .total => 934
  | .copy => 950
  | .next => 974
  | .back => 984

def code : Block → List Op
  | .test => [br .geu 25 24 110]
  | .args => [ins (.slli 6 25 5),ins (.load .double 11 2 56) 2,ins (.add 11 11 6) 2,
    ins (.slli 6 25 11),ins (.load .double 10 2 32) 2,ins (.add 10 10 6) 2,
    ins (.store .double 10 2 104) 2,li 5 4096,ins (.add 12 26 5)]
  | .init => [li 27 0]
  | .product => [ins (.slli 6 27 5),ins (.load .double 10 2 104) 2,ins (.add 10 10 6) 2,
    ins (.slli 7 25 5),ins (.load .double 11 2 40) 2,ins (.add 11 11 7) 2,add 12 2 144 2]
  | .total => [ins (.slli 6 27 5),ins (.add 10 26 6),add 11 2 144 2,add 12 2 112 2]
  | .copy => [ins (.slli 5 27 5),ins (.add 5 5 26) 2,mov 11 5,
    ins (.load .double 10 2 112) 2,ins (.store .double 10 11 0) 2,
    ins (.load .double 10 2 120) 2,ins (.store .double 10 11 8) 2,
    ins (.load .double 10 2 128) 2,ins (.store .double 10 11 16) 2,
    ins (.load .double 10 2 136) 2,ins (.store .double 10 11 24) 2]
  | .next => [add 27 27 1 2,li 5 64 4,br .ltu 27 5 (-68)]
  | .back => [add 25 25 1 2,ins (.jump (-108)) 2]

def checked (b : Block) :=
  Placed.checkFragment .verify (offset b) ((code b).map lower)

theorem linked (b : Block) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Child) : call b ∈ Calls.calls .verify := by
  cases b <;> decide +kernel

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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
