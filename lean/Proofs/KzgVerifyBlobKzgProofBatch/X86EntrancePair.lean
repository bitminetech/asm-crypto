import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2400000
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


open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (callerStack)

attribute [local irreducible] cpu

structure Same (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  cfg : s.regs.get .rdi = t.regs.get .rdi
  blobs : s.regs.get .rsi = t.regs.get .rsi
  keys : s.regs.get .rdx = t.regs.get .rdx
  proofs : s.regs.get .rcx = t.regs.get .rcx
  scratch : s.regs.get .r8 = t.regs.get .r8
  out : s.regs.get .r9 = t.regs.get .r9

variable {ctx : Context} {v : Input} {s t u z : Cpu} {e : Events} {ok : Bool}

theorem Entry.public (h : Entry ctx v s) (g : Entry ctx v t) (p : Same s t) :
    Public (cpu .save s) (cpu .save t) := by
  refine ⟨?_⟩
  rw [h.toSave.preserves.args,g.toSave.preserves.args]
  unfold captured callerStack
  rw [Snapshot.mk.injEq]
  refine ⟨?_,p.cfg,p.blobs,p.keys,p.proofs,p.scratch,p.out,BitVec.eq_of_toNat_eq (h.blobs.trans g.blobs.symm)⟩
  exact congrArg (fun n : BitVec 64 => n - 48#64 - 104#64) p.stack

inductive Outcome (ctx : Context) (v : Input) (s u : Cpu) : Bool → Prop where
  | rejected (ref : u.regs.get .rax = (reference v).1 ∧ (reference v).2 = none)
      (restore : Restoration s u) : Outcome ctx v s u false
  | accepted (matched : Matched v) (actual : u = opened s) (frame : Preserved s u)
      (pos : u.rip = ctx.base + 69#64) : Outcome ctx v s u true

structure Run (ctx : Context) (v : Input) (s : Cpu) (e : Events) (u : Cpu) (ok : Bool) : Prop where
  path : LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s e u
  bound : e.length ≤ count .save + Bound
  result : Outcome ctx v s u ok

theorem Entry.join (h : Entry ctx v s) (body : Screen ctx v (cpu .save s) e u ok)
    (pass : ok = true → u = opened s)
    (fail : ok = false → Restored (cpu .save s) u) :
    Run ctx v s (log .save s ++ e) u ok := by
  refine ⟨h.toSave.run.append body.run.path,?_,?_⟩
  · rw [List.length_append,length]
    exact Nat.add_le_add_left body.bound _
  · cases ok
    · exact .rejected body.outcome.answer (h.toSave.restore (fail rfl))
    · cases body.outcome with
      | next pos matched =>
        exact .accepted matched (pass rfl) ((pass rfl).symm ▸ (h.ok matched).1) pos

theorem Entry.pair (h : Entry ctx v s) (g : Entry ctx v t) (p : Same s t) :
    ∃ e u z ok, Run ctx v s e u ok ∧ Run ctx v t e z ok := by
  obtain ⟨d,i,j,k,l,r,good,bad⟩ := h.checks.pair g.checks (h.public g p)
  have eq := h.toSave.trace g.toSave p.stack p.blobs
  refine ⟨_,i,j,k,h.join l (fun a => (good a).1) (fun a => (bad a).1),?_⟩
  rw [eq]
  exact g.join r (fun a => (good a).2) (fun a => (bad a).2)

#print axioms Entry.public
#print axioms Entry.join
#print axioms Entry.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
