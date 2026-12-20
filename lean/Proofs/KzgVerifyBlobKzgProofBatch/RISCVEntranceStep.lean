import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceCode

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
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

open Crypto.Kzg.BatchImages.RISCV64 (startCode ops reportShort)
open Records (Context Events)


def cpu (k : Part) (s : CPU) := execute (block k) s
def log (k : Part) (s : CPU) : Events := observations ((block k).map lower) s

structure Step (ctx : Context) (k : Part) (s : CPU) : Prop where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (offset k)
  profile : ctx.profile ∈ riscvShaCalls
  code : Placed.Installed ctx.profile ctx.base s
  entry : CodeGrants (Calls.bytes ctx.profile) ctx.base s
  grants : DataGrants ((block k).map lower) s

variable {ctx : Context} {k : Part} {s t : CPU}

theorem Step.run (h : Step ctx k s) :
    Path ctx.profile ctx.base s (log k s) (cpu k s) := by
  have path := Placed.fragment_replay (off := offset k) (ops := (block k).map lower)
    (placed k h.profile) h.pc h.code h.entry h.grants
  rw [Crypto.AES128CTR.RISCV64.run_core] at path
  exact path

def count : Part → Nat
  | .save => 18
  | .capacity => 5
  | .keys => 2
  | .proofs => 2
  | .short => 16
  | .bad => 16

theorem length (k : Part) (s : CPU) : (log k s).length = count k := by
  cases k <;> rfl

#print axioms Step.run
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
