import Proofs.KzgVerifyCellKzgProofBatch.RISCVExpansionPair

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add)

inductive Block where
  | init | test | lookup | args | copy | back

def offset : Block → Nat
  | .init => 794
  | .test => 796
  | .lookup => 800
  | .args => 810
  | .copy => 828
  | .back => 844

def code : Block → List Op
  | .init => [li 25 0]
  | .test => [br .geu 25 24 52]
  | .lookup => [ins (.slli 6 25 3),ins (.add 6 6 19) 2,ins (.load .double 6 6 0)]
  | .args => [ins (.slli 6 6 11) 2,ins (.add 14 22 6),ins (.slli 6 25 5),
    ins (.load .double 13 2 56) 2,ins (.add 13 13 6) 2,li 15 32 4]
  | .copy => [ins (.load .double 5 14 0),ins (.store .double 5 13 0),
    add 14 14 8 2,add 13 13 8 2,add 15 15 (-8) 2,ins (.branch .ne 15 0 (-14)) 2]
  | .back => [add 25 25 1 2,ins (.jump (-50)) 2]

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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift
