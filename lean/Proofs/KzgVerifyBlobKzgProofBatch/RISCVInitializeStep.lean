import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeOps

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

def cpu (s : CPU) := execute ops s
def log (s : CPU) : Events := observations (ops.map lower) s

structure Step (ctx : Context) (s : CPU) : Prop where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (start)
  profile : ctx.profile ∈ riscvShaCalls
  code : Placed.Installed ctx.profile ctx.base s
  entry : CodeGrants (Calls.bytes ctx.profile) ctx.base s
  grants : DataGrants (ops.map lower) s

variable {ctx : Context} {s t : CPU}

theorem Step.run (h : Step ctx s) :
    Path ctx.profile ctx.base s (log s) (cpu s) := by
  have path := Placed.fragment_replay (off := start) (ops := ops.map lower)
    (linked h.profile) h.pc h.code h.entry h.grants
  rw [Crypto.AES128CTR.RISCV64.run_core] at path
  exact path

theorem length (s : CPU) : (log s).length = 29 := by
  rw [log,Crypto.AES128CTR.RISCV64.observations_length,List.length_map]
  rfl

theorem Step.trace (h : Step ctx s) (g : Step ctx t)
    (sp : s.reg 2 = t.reg 2) (b : s.reg 11 = t.reg 11)
    (k : s.reg 12 = t.reg 12) (p : s.reg 13 = t.reg 13) : log s = log t := by
  have ready : Crypto.Poly1305.RISCV64.PublicFlow [2,11,12,13] s t := by
    refine ⟨h.pc.trans g.pc.symm,?_⟩
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact sp
    · exact b
    · exact k
    · exact p
  exact (Crypto.Poly1305.RISCV64.flow_fragment (ops := ops) (after := [])
    (by decide +kernel) ready).1

#print axioms Step.trace

#print axioms Step.run
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
