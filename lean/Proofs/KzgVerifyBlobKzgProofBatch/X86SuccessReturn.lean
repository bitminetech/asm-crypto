import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptLeg
import Proofs.KzgVerifyBlobKzgProofBatch.X86SuccessOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Success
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

open Records (Context)

structure Start (ctx : Context) (s : Cpu) : Prop where
  pc : s.rip = ctx.base + 2268#64
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  image : loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  code : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth
  live : s.ms = none
  grants : Ready ctx.auth s ops
  ret : canonical (s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64)) = true

structure Returned (s t : Cpu) : Prop where
  status : t.regs.get .rax = 0
  live : t.ms = none
  df : t.flags.df = s.flags.df
  stack : t.regs.get .rsp = s.regs.get .rsp + 104#64 + 56#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64)
  mem : t.mem = s.mem
  saved : ∀ j : Fin 6, t.regs.get (Crypto.X86_64.savedReg j) =
    s.mem.readSize .q (s.regs.get .rsp + 104#64 + BitVec.ofNat 64 (8 * (5 - j.val)))

variable {ctx : Context} {s t : Cpu}

theorem Start.result (h : Start ctx s) : Returned s (cpu s) := by
  obtain ⟨value,live,ram,stack,dir,_⟩ := reported s h.live
  have done := leave_effect .blob (execute status s) live (by rw [ram,stack];exact h.ret)
  rw [ram,stack,dir,value] at done
  unfold cpu ops
  rw [execute_append]
  obtain ⟨val,alive,df,sp,pc,mem,slots⟩ := done
  exact ⟨val,alive,df,sp,pc,mem,slots⟩

theorem Start.run (h : Start ctx s) :
    LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (log s) (cpu s) := by
  obtain ⟨_,path,_,obs⟩ := Block.replay_sequence (ops := ops) (off := 2268)
    (placed ctx.adx h.profile) h.pc h.code h.image h.grants
  rw [obs] at path
  exact path

theorem Start.trace (h : Start ctx s) (g : Start ctx t) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    log s = log t := by
  obtain ⟨_,ls,_,ss,_,ps⟩ := reported s h.live
  obtain ⟨_,lt,_,st,_,pt⟩ := reported t g.live
  have eq : observations status s = observations status t := by
    change [(s.rip,_,[])] = [(t.rip,_,[])]
    rw [h.pc,g.pc]
  rw [log,log,ops,Crypto.BlsG1Neg.X86_64.observations_append,
    Crypto.BlsG1Neg.X86_64.observations_append,eq,Reject.return_events _ ls,Reject.return_events _ lt,
    ps,pt,ss,st,h.pc,g.pc,sp]

#print axioms Start.result
#print axioms Start.run
#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Success
