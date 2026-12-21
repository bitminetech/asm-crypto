import Proofs.KzgVerifyCellKzgProofBatch.ScaleAdvance
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationRetain
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add lift)

inductive Child where
  | pow | mul

def call : Child → CellRoutine.Call
  | .pow => ⟨1080,"crypto_kzg_fr_pow",-11840⟩
  | .mul => ⟨1098,"crypto_kzg_fr_mul",-13808⟩

inductive Block where
  | init | test | power | mul | back

def offset : Block → Nat
  | .init => 1028
  | .test => 1062
  | .power => 1066
  | .mul => 1084
  | .back => 1102

def code : Block → List Op
  | .init => [lift (.lui 5 262144),add 5 5 32,ins (.add 26 22 5),li 5 64 4,
    ins (.store .double 5 26 32),ins (.store .double 0 26 40),
    ins (.store .double 0 26 48),ins (.store .double 0 26 56),li 25 0]
  | .test => [br .geu 25 24 44]
  | .power => [mov 12 26,ins (.slli 6 25 5),ins (.load .double 10 2 56) 2,
    ins (.add 10 10 6) 2,add 11 26 32]
  | .mul => [ins (.slli 6 25 5),ins (.load .double 12 2 64) 2,
    ins (.add 12 12 6) 2,ins (.load .double 10 2 40) 2,ins (.add 10 10 6) 2,mov 11 26]
  | .back => [add 25 25 1 2,ins (.jump (-42)) 2]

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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
