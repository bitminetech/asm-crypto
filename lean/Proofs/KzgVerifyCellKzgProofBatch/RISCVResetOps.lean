import Proofs.KzgVerifyCellKzgProofBatch.RISCVShiftPair
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add lift)

inductive Block where
  | setup | iter | index

def offset : Block → Nat
  | .setup => 848
  | .iter => 866
  | .index => 876

def code : Block → List Op
  | .setup => [lift (.lui 5 262144),add 5 5 96,ins (.add 26 22 5),mov 13 26,
    li 15 1,ins (.slli 15 15 11) 2]
  | .iter => [ins (.store .double 0 13 0),add 13 13 8 2,add 15 15 (-8) 2,
    ins (.branch .ne 15 0 (-8)) 2]
  | .index => [li 25 0]

def checked (b : Block) :=
  Placed.checkFragment .verify (offset b) ((code b).map lower)

theorem linked (b : Block) : checked b = true := by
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
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
