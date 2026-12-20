import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceSave

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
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


open Crypto.RISCV64 (reg_put reg_advance pc_advance)
open Crypto.Poly1305.RISCV64 (callerEnter scalar)
open Crypto.BlsXmd.RISCV64 (mov ld)
open Crypto.Kzg.BatchImages.RISCV64 (locals captureArgs)

variable {ctx : Context} {s t : CPU}

theorem Save.trace (h : Save ctx s) (g : Save ctx t)
    (stack : s.reg 2#5 = t.reg 2#5)
    (blob : s.reg 11#5 = t.reg 11#5) :
    log .save s = log .save t := by
  have pc := h.pc.trans g.pc.symm
  have ready : Crypto.Poly1305.RISCV64.PublicFlow [2#5,11#5] s t := by
    refine ⟨pc,?_⟩
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact stack
    · exact blob
  exact (Crypto.Poly1305.RISCV64.flow_fragment (ops := block .save) (after := [])
    (by decide +kernel) ready).1

#print axioms Save.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
