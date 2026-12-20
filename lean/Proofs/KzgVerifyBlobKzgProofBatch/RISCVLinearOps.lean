import Proofs.KzgVerifyBlobKzgProofBatch.LinearFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

def offset : Linear → Nat
  | .proofs => 680
  | .products => 764
  | .differences => 972
def call (l : Linear) : Call := (offset l + 50,"crypto_kzg_g1_lincomb",-3680)
def gap (l : Linear) : BitVec 64 := BitVec.ofNat 64 (l.result - 524288)

def scalar (l : Linear) : Addr := if l = .products then 8 else 0
def fetch (l : Linear) : List Op := [
  lift (.lui 5 524288),add 5 5 (gap l),ins (.add 10 21 5),
  (if l = .differences then ins (.load .double 11 2 16) 2 else mov 11 26),
  ins (.load .double 12 2 (scalar l)) 2,mov 13 23,ins (.load .double 14 2 32) 2]
def store : List Op := [ins (.store .double 13 14 0) 2,li 5 36864,add 5 5 296,
  ins (.slli 13 13 5) 2,ins (.add 5 5 13) 2,ins (.store .double 5 14 8)]
def arrange : List Op := [mov 5 10,mov 10 11,mov 11 12,mov 12 14,add 13 14 8,mov 14 5]
def ops (l : Linear) := fetch l ++ store ++ arrange

theorem linked (l : Linear) {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p (offset l) ((ops l).map core) = true ∧ call l ∈ riscvCalls := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (offset l) ((ops l).map core)) = true := by cases l <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases l <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs
