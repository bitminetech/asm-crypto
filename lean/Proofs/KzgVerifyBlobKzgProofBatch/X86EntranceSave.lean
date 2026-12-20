import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceChecks

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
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


open Crypto.Kzg.BatchImages.X86_64 (start_effect captureArgs listCount locals subWidth)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution entered_caller_state move_effect load_word_effect)

structure Save (ctx : Context) (s : Cpu) : Prop extends Step ctx .save s where
  live : s.ms = none

def captured (s : Cpu) : Snapshot :=
  ⟨callerStack s 104,s.regs.get .rdi,
    s.regs.get .rsi,
    s.regs.get .rdx,
    s.regs.get .rcx,
    s.regs.get .r8,
    s.regs.get .r9,listCount s⟩

variable {ctx : Context} {s t : Cpu}

theorem Save.result (h : Save ctx s) :
    let u := cpu .save s
    u.rip = ctx.base + 27#64 ∧ u.mem = pushedMemory s 6 ∧
      u.ms = none ∧ snapshot u = captured s := by
  obtain ⟨live,pos,sp,mem,cfg,rest⟩ := start_effect .blob s h.live
  obtain ⟨scratch,out,n⟩ := rest
  rw [h.pc,BitVec.add_assoc] at pos
  refine ⟨pos,mem,live,?_⟩
  have remain :
      let u := execute (startCode .blob) s
      u.regs.get .rsi = s.regs.get .rsi ∧ u.regs.get .rdx = s.regs.get .rdx ∧
        u.regs.get .rcx = s.regs.get .rcx := by
    dsimp only [startCode]
    rw [execute_append,caller_enter_execution _ _ _ h.live]
    obtain ⟨health,_,regs,_⟩ := entered_caller_state s (locals .blob) (subWidth .blob)
    generalize Crypto.Poly1305.X86_64.enteredCaller s (locals .blob) (subWidth .blob) = u at health regs ⊢
    rw [h.live] at health
    simp (config := {decide := true}) [captureArgs,execute,move_effect,load_word_effect,health,regs]
  unfold snapshot captured
  rw [Snapshot.mk.injEq]
  exact ⟨sp,cfg,remain.1,remain.2.1,remain.2.2,scratch,out,n⟩

theorem Save.run (h : Save ctx s) :
    LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (log .save s) (cpu .save s) :=
  h.toStep.run

#print axioms Save.result
#print axioms Save.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
