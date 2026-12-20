import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceChecks

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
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


open Crypto.Kzg.BatchImages.RISCV64 (start_effect captureArgs listCount locals)
open Crypto.Poly1305.RISCV64 (reservedStack)
open Crypto.AES128CTR.RISCV64 (run_core run_keeps_register)
open Crypto.Kzg.BatchImages.RISCV64 (stackMemory)

structure Save (ctx : Context) (s : CPU) : Prop extends Step ctx .save s

def captured (s : CPU) : Snapshot :=
  ⟨reservedStack s 48,s.reg 10,
    s.reg 11,
    s.reg 12,
    s.reg 13,
    s.reg 14,
    s.reg 15,listCount s⟩

variable {ctx : Context} {s t : CPU}

theorem Save.result (h : Save ctx s) :
    let u := cpu .save s
    u.pc = ctx.base + 38#64 ∧ u.mem = stackMemory s ∧
      snapshot u = captured s := by
  obtain ⟨pos,sp,mem,cfg,rest⟩ := start_effect .blob s
  obtain ⟨scratch,out,n⟩ := rest
  rw [h.pc,BitVec.add_assoc] at pos
  refine ⟨pos,mem,?_⟩
  have keep (r : Crypto.RISCV64.Reg) (hold : ∀ op ∈ ((block .save).map lower), op.registerTarget ≠ some r) :
      (cpu .save s).reg r = s.reg r := by
    have p := run_keeps_register _ s _ hold
    rw [run_core] at p
    exact p
  have remain := And.intro (keep 11 (by decide +kernel))
    (And.intro (keep 12 (by decide +kernel)) (keep 13 (by decide +kernel)))
  unfold snapshot captured
  rw [Snapshot.mk.injEq]
  exact ⟨sp,cfg,remain.1,remain.2.1,remain.2.2,scratch,out,n⟩

theorem Save.run (h : Save ctx s) :
    Path ctx.profile ctx.base s (log .save s) (cpu .save s) :=
  h.toStep.run

#print axioms Save.result
#print axioms Save.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
