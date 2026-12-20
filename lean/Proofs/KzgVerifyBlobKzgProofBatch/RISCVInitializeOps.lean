import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntrancePair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Records (Context Events)


open Crypto.RISCV64 (Reg)
open Crypto.BlsXmd.RISCV64 (add ld)

def pointer (dst src : Reg) := [ld 5 src 8,ins (.add dst src 5)]
def payload := pointer 18 11 ++ pointer 19 12 ++ pointer 20 13 ++ [add 21 21 8 2]
def strides : List Op := [lift (.lui 5 532480),ins (.add 25 21 5),li 5 144 4,
  .mul false 6 23 5,ins (.slli 7 23 5),ins (.add 26 25 6),ins (.add 27 26 6),ins (.add 8 27 7)]
def store (d : Addr) := ins (.store .double 5 2 d) 2
def advance (r : Reg) := ins (.add 5 5 r) 2
def slots := [ins (.add 5 8 7),store 0,advance 7,store 8,advance 7,store 16,advance 6,store 24]
def finish : List Op := [li 28 160 4,.mul false 28 28 23,advance 28,add 5 5 88,store 32,li 24 0]

def start := 72
def ops := payload ++ strides ++ slots ++ finish

def checked (p : Placement) :=
  Placed.checkFragment p start (ops.map lower)

theorem linked {p : Placement} (profile : p ∈ riscvShaCalls) :
    checked p = true := by
  have all : riscvShaCalls.all checked = true := by
    decide +kernel
  exact List.all_eq_true.mp all p profile

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
