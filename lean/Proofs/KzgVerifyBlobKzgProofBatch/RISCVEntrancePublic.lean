import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceFrame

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


structure Public (s t : CPU) : Prop where
  args : snapshot s = snapshot t

variable {ctx : Context} {v : Input} {s t u z : CPU} {proof : Bool}

theorem Public.stack (p : Public s t) : s.reg 2 = t.reg 2 :=
  congrArg Snapshot.stack p.args

theorem Public.next (p : Public s t) (l : snapshot u = snapshot s) (r : snapshot z = snapshot t) :
    Public u z := by
  refine ⟨l.trans (p.args.trans r.symm)⟩

theorem Public.capacity (p : Public s t) (h : Capacity ctx v s) (g : Capacity ctx v t) :
    log .capacity s = log .capacity t ∧ Public (cpu .capacity s) (cpu .capacity t) :=
  ⟨h.trace g (congrArg Snapshot.scratch p.args),
    p.next h.frame g.frame⟩

theorem Public.compare (p : Public s t) (h : Length ctx v proof s) (g : Length ctx v proof t) :
    log (part proof) s = log (part proof) t ∧ Public (cpu (part proof) s) (cpu (part proof) t) := by
  refine ⟨h.trace g ?_,p.next h.frame g.frame⟩
  cases proof
  · exact congrArg Snapshot.keys p.args
  · exact congrArg Snapshot.proofs p.args

theorem Public.exit (p : Public s t) (h : Early ctx proof s) (g : Early ctx proof t) :
    log (exitPart proof) s = log (exitPart proof) t :=
  h.trace g p.stack

#print axioms Public.capacity
#print axioms Public.compare
#print axioms Public.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
