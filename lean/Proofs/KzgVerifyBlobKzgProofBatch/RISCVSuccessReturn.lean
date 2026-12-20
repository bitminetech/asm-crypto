import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptLeg
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSuccessOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success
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
open Records (Context)
open Crypto.AES128CTR.RISCV64 (observations_append runDecoded)
open Crypto.Poly1305.RISCV64 (savedOffset)

structure Start (ctx : Context) (s : CPU) : Prop where
  pc : s.pc = ctx.base + 1242#64
  profile : ctx.profile ∈ riscvShaCalls
  code : Placed.Installed ctx.profile ctx.base s
  entry : CodeGrants (Calls.bytes ctx.profile) ctx.base s
  grants : DataGrants (ops.map lower) s

structure Returned (s t : CPU) : Prop where
  status : t.reg 10 = 0
  stack : t.reg 2 = s.reg 2 - 48#64 + 160#64
  pc : t.pc = s.mem.read64 (s.reg 2 - 48#64 + 48#64) &&& ~~~(1#64)
  mem : t.mem = s.mem
  saved : ∀ slot ∈ frameSlots, t.reg slot.register =
    s.mem.read64 (s.reg 2 - 48#64 + savedOffset 48 slot)

variable {ctx : Context} {s t : CPU}

theorem Start.result (_h : Start ctx s) : Returned s (cpu s) := by
  obtain ⟨value,ram,stack,_⟩ := reported s
  have done := leave_effect .blob (execute status s)
  unfold cpu ops
  rw [execute_append]
  obtain ⟨val,sp,pc,mem,slots⟩ := done
  rw [stack] at sp pc
  rw [ram] at pc
  refine ⟨val.trans value,sp,pc,mem.trans ram,?_⟩
  intro slot member
  rw [slots slot member,ram,frameSlotAddress]
  change (execute status s).reg 2#5 = s.reg 2 - 48#64 at stack
  rw [stack]
  rfl

theorem Start.run (h : Start ctx s) :
    Path ctx.profile ctx.base s (log s) (cpu s) := by
  have path := Placed.fragment_replay (ops := ops.map lower) (off := 1242)
    (placed h.profile) h.pc h.code h.entry h.grants
  exact path

theorem Start.trace (h : Start ctx s) (g : Start ctx t) (sp : s.reg 2 = t.reg 2) :
    log s = log t := by
  have head : observations (status.map lower) s = observations (status.map lower) t := by
    change [[Access.fetch s.pc 2],[Access.fetch (s.pc+2#64) 2]] =
      [[Access.fetch t.pc 2],[Access.fetch (t.pc+2#64) 2]]
    rw [h.pc,g.pc]
  have eq : (runDecoded (status.map lower) s).reg 2#5 =
      (runDecoded (status.map lower) t).reg 2#5 :=
    (reported s).2.2.1.trans ((congrArg (· - 48#64) sp).trans (reported t).2.2.1.symm)
  have next : (runDecoded (status.map lower) s).pc = (runDecoded (status.map lower) t).pc :=
    (reported s).2.2.2.trans ((congrArg (· + 4#64) (h.pc.trans g.pc.symm)).trans (reported t).2.2.2.symm)
  rw [log,log,ops,List.map_append,observations_append,observations_append,head,
    Reject.return_events _ _ next eq]

#print axioms Start.result
#print axioms Start.run
#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success
