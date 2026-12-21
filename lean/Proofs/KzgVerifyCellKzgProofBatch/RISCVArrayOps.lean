import Proofs.KzgVerifyCellKzgProofBatch.RISCVScreen

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 42000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays

open Blocks (Context Path Installed Passed lower)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op observations execute)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.BlsXmd.RISCV64 (ins add lift li)

def strides : List Op := [lift (.lui 5 278528),ins (.add 5 5 22) 2,
  ins (.slli 6 24 3),ins (.slli 7 24 5),li 28 144 4,.mul false 28 28 24]

def store (d : Addr) := ins (.store .double 5 2 d) 2
def advance (r : Reg) := ins (.add 5 5 r) 2
def points := [store 0,advance 6,store 8,advance 6,store 16,advance 28,store 24,advance 28,store 32]
def scalars := [ins (.slli 29 24 11),advance 29,store 40,advance 7,store 48,advance 7,store 56,
  advance 7,store 64,advance 7,store 72]
def finish : List Op := [li 29 4096,add 29 29 (-1936),.mul false 29 29 24,
  advance 29,add 5 5 112,store 80,li 25 0,ins (.store .double 0 2 88) 2]

def ops := strides ++ points ++ scalars ++ finish
def checked := Placed.checkFragment .verify 126 (ops.map lower)

theorem linked : checked = true := by
  decide +kernel

theorem replay {c : Context} {l : Layout} {v : Input} {s t : CPU}
    (p : Passed c l v s t) (grants : DataGrants (ops.map lower) t) :
    Path c t (observations ops t) (execute ops t) := by
  have path := Placed.fragment_replay (off := 126) (ops := ops.map lower)
    linked p.pc p.image.1 p.image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays
