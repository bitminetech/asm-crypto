import Proofs.KzgVerifyCellKzgProofBatch.PacketTail
import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleKeep
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add lift)

inductive Child where
  | flip | subtract | sum | twist | check

def call : Child → CellRoutine.Call
  | .flip => ⟨1242,"crypto_bls_g1_neg",-34480⟩
  | .subtract => ⟨1266,"crypto_bls_g1_add",-36096⟩
  | .sum => ⟨1290,"crypto_bls_g1_add",-36096⟩
  | .twist => ⟨1306,"crypto_bls_g2_neg",-29824⟩
  | .check => ⟨1328,"crypto_bls_pairing_check",-16160⟩

inductive Block where
  | count | first | power | flip | subtract | sum | twist | check

def offset : Block → Nat
  | .count => 1134
  | .first => 1152
  | .power => 1188
  | .flip => 1226
  | .subtract => 1246
  | .sum => 1270
  | .twist => 1294
  | .check => 1310

def code : Block → List Op
  | .count => [lift (.lui 5 270336),add 5 5 (-1344),ins (.add 26 22 5),li 5 2,ins (.store .double 5 26 0)]
  | .first => [lift (.lui 5 270336),add 5 5 (-1920),ins (.add 5 5 22) 2,mov 29 5,add 30 26 8,li 7 18]
  | .power => [lift (.lui 5 1200128),add 5 5 (-2048),ins (.add 5 5 9) 2,mov 29 5,add 30 26 152,li 7 36 4]
  | .flip => [lift (.lui 5 270336),add 5 5 (-1632),ins (.add 10 22 5),add 11 26 584]
  | .subtract => [lift (.lui 5 270336),add 5 5 (-1776),ins (.add 10 22 5),add 11 26 584,add 12 26 728]
  | .sum => [add 10 26 728,lift (.lui 5 270336),add 5 5 (-1488),ins (.add 11 22 5),add 12 26 440]
  | .twist => [add 11 26 584,lift (.lui 5 1179648),ins (.add 10 9 5)]
  | .check => [mov 10 26,lift (.lui 5 270336),add 5 5 (-472),ins (.add 11 22 5),mov 12 23,add 2 2 176 2]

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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
