import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationWeighted

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Expansion

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add)

inductive Step where
  | roots | reverse

def call : Step → CellRoutine.Call
  | .roots => ⟨768,"crypto_kzg_roots_of_unity",-10048⟩
  | .reverse => ⟨790,"crypto_kzg_bit_reversal",13792⟩

def offset : Step → Nat
  | .roots => 756
  | .reverse => 772

def code : Step → List Op
  | .roots => [mov 10 22,mov 11 10,ins (.auipc 10 0),add 10 10 664]
  | .reverse => [mov 10 22,ins (.auipc 11 12288),add 11 11 866,
    ins (.auipc 12 12288),add 12 12 866]

def checked (b : Step) :=
  Placed.checkFragment .verify (offset b) ((code b).map lower)

theorem linked (b : Step) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Step) : call b ∈ Calls.calls .verify := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Expansion
