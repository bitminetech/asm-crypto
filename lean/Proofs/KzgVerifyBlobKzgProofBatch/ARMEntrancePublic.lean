import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.ARM64 (startCode guardOps reportShort)
open Records (Context Events)


structure Public (s t : State) : Prop where
  args : snapshot s = snapshot t
  ret : s.mem.read64 (frameBase .blob s + 8#64) = t.mem.read64 (frameBase .blob t + 8#64)

variable {ctx : Context} {v : Input} {s t u z : State} {proof : Bool}

theorem Public.stack (p : Public s t) : s.sp = t.sp :=
  congrArg Snapshot.stack p.args

theorem Public.next (p : Public s t) (l : snapshot u = snapshot s) (r : snapshot z = snapshot t)
    (ls : u.mem = s.mem) (rs : z.mem = t.mem) :
    Public u z := by
  refine ⟨l.trans (p.args.trans r.symm),?_⟩
  have a : u.sp = s.sp := congrArg Snapshot.stack l
  have b : z.sp = t.sp := congrArg Snapshot.stack r
  unfold frameBase
  rw [ls,rs,a,b]
  exact p.ret

theorem Public.capacity (p : Public s t) (h : Capacity ctx v s) (g : Capacity ctx v t) :
    log .capacity s = log .capacity t ∧ Public (cpu .capacity s) (cpu .capacity t) :=
  ⟨h.trace g p.stack (congrArg Snapshot.scratch p.args),
    p.next h.frame g.frame h.segment.mem g.segment.mem⟩

theorem Public.compare (p : Public s t) (h : Length ctx v proof s) (g : Length ctx v proof t) :
    log (part proof) s = log (part proof) t ∧ Public (cpu (part proof) s) (cpu (part proof) t) := by
  refine ⟨h.trace g p.stack ?_,p.next h.frame g.frame h.segment.mem g.segment.mem⟩
  cases proof
  · exact congrArg Snapshot.keys p.args
  · exact congrArg Snapshot.proofs p.args

theorem Public.exit (p : Public s t) (h : Early ctx proof s) (g : Early ctx proof t) :
    log (exitPart proof) s = log (exitPart proof) t :=
  h.trace g p.stack p.ret

#print axioms Public.capacity
#print axioms Public.compare
#print axioms Public.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
