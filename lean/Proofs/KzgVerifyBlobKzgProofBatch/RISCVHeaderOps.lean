import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeCall
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptHeader
import Proofs.KzgCellChallenge.RISCVEndian

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.Kzg.CellChallenge.RISCV64 (storeOctet storeBytes stored_reverse)

def first : List Op := [
  ins (.load .double 13 2 24) 2,li 5 160 4,.mul false 5 5 23,
  add 6 5 32,add 5 5 56,ins (.store .double 5 13 0),li 5 24,
  ins (.store .double 5 13 8),ins (.store .double 6 13 16)]

def domain : List Op := [
  ins (.auipc 6 8192),add 6 6 948,ins (.load .double 5 6 0),ins (.store .double 5 13 24),
  ins (.load .double 5 6 8),ins (.store .double 5 13 32),
  li 5 16,ins (.slli 5 5 48) 2,ins (.store .double 5 13 40),mov 14 23]

def count := (List.range 8).flatMap (storeOctet 14 13 48)

def reset : List Op := [add 24 13 56,li 17 0,ins (.store .double 17 2 40) 2]
def ops := first ++ domain ++ count ++ reset

theorem linked {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p 332 (ops.map core) = true := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q 332 (ops.map core)) = true := by decide +kernel
  exact List.all_eq_true.mp all p profile

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
