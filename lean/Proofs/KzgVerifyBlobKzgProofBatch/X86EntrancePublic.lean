import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.X86_64 (startCode guardOps reportShort)
open Records (Context Events)


structure Public (s t : Cpu) : Prop where
  args : snapshot s = snapshot t

variable {ctx : Context} {v : Input} {s t u z : Cpu} {proof : Bool}

theorem Public.stack (p : Public s t) : s.regs.get .rsp = t.regs.get .rsp :=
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
