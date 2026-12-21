import Proofs.KzgRecoverCellsAndKzgProofs.RISCVTransformRoots

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add lift)

inductive Step where
  | roots | reverse | reduced

def call : Step → CellRoutine.Call
  | .roots => ⟨200,"crypto_kzg_roots_of_unity",-22576⟩
  | .reverse => ⟨298,"crypto_kzg_bit_reversal",1264⟩
  | .reduced => ⟨318,"crypto_kzg_roots_of_unity",-22576⟩

def offset : Step → Nat
  | .roots => 180
  | .reverse => 280
  | .reduced => 302

def code : Step → List Op
  | .roots => [lift (.lui 5 524288),ins (.add 25 20 5),mov 10 25,mov 11 10,
    ins (.auipc 10 (-12288#64)),add 10 10 992]
  | .reverse => [mov 10 26,ins (.auipc 11 0),add 11 11 1118,ins (.auipc 12 0),add 12 12 1118]
  | .reduced => [lift (.lui 10 1572864),ins (.add 10 10 20) 2,mov 11 10,
    ins (.auipc 10 (-12288#64)),add 10 10 858]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
