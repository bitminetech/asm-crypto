import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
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


open Records (Context Events)


theorem events_append (xs ys : List Instr) (s : Cpu) :
    eventsFor (xs ++ ys) s = eventsFor xs s ++ eventsFor ys (execute xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,eventsFor,execute,List.foldl_cons,ih]

theorem log_eq (s : Cpu) :
    log s = eventsFor payload s ++ eventsFor strides (loadedArgs s) ++
      eventsFor slots (scaled s) ++ eventsFor finish (stored s) := by
  simp only [log,ops,events_append,execute_append,stored,scaled,loadedArgs]

attribute [local irreducible] loadedArgs scaled stored cpu
variable {ctx : Context} {s t : Cpu}

theorem Start.trace (h : Start ctx s) (g : Start ctx t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (b : s.regs.get .rsi = t.regs.get .rsi)
    (k : s.regs.get .rdx = t.regs.get .rdx) (p : s.regs.get .rcx = t.regs.get .rcx) :
    log s = log t := by
  have pc := h.pc.trans g.pc.symm
  rw [log_eq,log_eq,payload_trace s h.live,payload_trace t g.live,
    strides_trace (loadedArgs s) h.aliveA,strides_trace (loadedArgs t) g.aliveA,
    slots_trace _ h.aliveB,slots_trace _ g.aliveB,
    finish_trace _ h.aliveC,finish_trace _ g.aliveC]
  simp only [h.slots.2.2.1,g.slots.2.2.1,h.slots.1.1,g.slots.1.1,
    h.strides.2.2.1,g.strides.2.2.1,h.strides.1.1,g.strides.1.1,
    h.payload.2.2.2.2.2.2.2.2.1,g.payload.2.2.2.2.2.2.2.2.1,h.payload.1,g.payload.1,
    pc,sp,b,k,p]

theorem Start.pair (h : Start ctx s) (g : Start ctx t)
    (same : Entrance.snapshot s = Entrance.snapshot t) :
    ∃ e : Events, e.length = 31 ∧
      LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s e (cpu s) ∧
      LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth t e (cpu t) := by
  have tr := h.trace g (congrArg Entrance.Snapshot.stack same)
    (congrArg Entrance.Snapshot.blobs same) (congrArg Entrance.Snapshot.keys same)
    (congrArg Entrance.Snapshot.proofs same)
  refine ⟨_,length s,h.run,?_⟩
  rw [tr]
  exact g.run

#print axioms Start.trace
#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
