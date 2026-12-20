import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceReturn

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


open Crypto.Kzg.BatchResult (required)

structure Segment (ctx : Context) (s : Cpu) (e : Events) (t : Cpu) (n : Nat) : Prop where
  path : LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s e t
  mem : t.mem = s.mem
  size : e.length = n

variable {ctx : Context} {v : Input} {s t u : Cpu} {proof : Bool} {d f : Events} {m n : Nat}

theorem Segment.append (a : Segment ctx s d t m) (b : Segment ctx t f u n) :
    Segment ctx s (d ++ f) u (m+n) :=
  ⟨a.path.append b.path,b.mem.trans a.mem,by rw [List.length_append,a.size,b.size]⟩

theorem Capacity.segment (h : Capacity ctx v s) :
    Segment ctx s (log .capacity s) (cpu .capacity s) (count .capacity) :=
  ⟨h.toStep.run,h.result.2.1,length _ _⟩

theorem Length.segment (h : Length ctx v proof s) :
    Segment ctx s (log (part proof) s) (cpu (part proof) s) (count (part proof)) :=
  ⟨h.toStep.run,h.result.2.1,length _ _⟩

theorem Early.segment (h : Early ctx proof s) :
    Segment ctx s (log (exitPart proof) s) (cpu (exitPart proof) s) (count (exitPart proof)) :=
  ⟨h.run,h.result.mem,length _ _⟩

def Matched (v : Input) :=
  required v.blobs.size ≤ v.capacity ∧ v.commitments.size = v.blobs.size ∧ v.proofs.size = v.blobs.size

inductive EndState (ctx : Context) (v : Input) (t : Cpu) : Bool → Prop where
  | stop {short s} (ret : Returned short s t) (result : reference v = (code short,none)) :
      EndState ctx v t false
  | next (pos : t.rip = ctx.base + 69#64) (ok : Matched v) : EndState ctx v t true

theorem EndState.answer (h : EndState ctx v t false) :
    t.regs.get .rax = (reference v).1 ∧ (reference v).2 = none := by
  cases h with
  | stop ret result => rw [result]; exact ⟨ret.status,rfl⟩

def Bound := 18

structure Screen (ctx : Context) (v : Input) (s : Cpu) (e : Events) (t : Cpu) (ok : Bool) : Prop where
  run : Segment ctx s e t e.length
  bound : e.length ≤ Bound
  outcome : EndState ctx v t ok

theorem Segment.screen {ok : Bool} (h : Segment ctx s d t m)
    (bound : m ≤ Bound) (outcome : EndState ctx v t ok) : Screen ctx v s d t ok :=
  ⟨⟨h.path,h.mem,rfl⟩,h.size ▸ bound,outcome⟩

#print axioms Segment.append
#print axioms Capacity.segment
#print axioms Length.segment
#print axioms Early.segment
#print axioms EndState.answer
#print axioms Segment.screen
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
