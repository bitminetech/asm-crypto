import Proofs.KzgVerifyCellKzgProofBatch.RISCVValidationInputs

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 42000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge

open Blocks (Context Path Installed Passed lower)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op observations execute)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.BlsXmd.RISCV64 (ins add lift li mov)

def header : List Op := [
  lift (.lui 5 274432),add 5 5 40,ins (.add 26 22 5),
  ins (.load .double 5 2 88) 2,ins (.store .double 5 26 0),
  ins (.load .double 5 2 0) 2,ins (.store .double 5 26 8),
  ins (.store .double 24 26 16),
  ins (.load .double 5 2 8) 2,ins (.store .double 5 26 24),
  ins (.store .double 19 26 32),ins (.store .double 20 26 40),ins (.store .double 21 26 48)]

def setup : List Op := [
  mov 10 26,ins (.load .double 11 2 72) 2,lift (.lui 5 262144),ins (.add 12 22 5)]

def size : List Op := [
  ins (.load .double 5 10 0),ins (.load .double 6 10 16),li 7 48 4,
  .mul false 5 5 7,li 7 4096,add 7 7 (-1984),.mul false 6 6 7,
  ins (.add 5 5 6) 2,add 5 5 112,ins (.store .double 5 11 0)]

def ops := header ++ setup ++ size
def checked := Placed.checkFragment .verify 430 (ops.map lower)

theorem linked : checked = true := by
  decide +kernel

theorem replay {c : Context} {l : Layout} {v : Input} {s t : CPU}
    {p : Table.Prefix} {ys ps} (h : Proofs.Completed c l v s p ys ps t) (grants : DataGrants (ops.map lower) t) :
    Path c t (observations ops t) (execute ops t) := by
  have path := Placed.fragment_replay (off := 430) (ops := ops.map lower)
    linked h.pc h.image.1 h.image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
