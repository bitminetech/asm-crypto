import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceGates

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

open Crypto.Kzg.BatchImages.X86_64 (reportShort)

open Records (Context)

def exitPart (short : Bool) : Part := if short then .short else .bad
def code (short : Bool) : BitVec 64 := if short then 1 else 15
def report (short : Bool) : List Instr :=
  [if short then reportShort else Crypto.Kzg.BatchImages.X86_64.Lengths.report]

theorem block_exit (short : Bool) : block (exitPart short) = report short ++ leave .blob := by
  cases short <;> rfl

structure Early (ctx : Context) (short : Bool) (s : Cpu) : Prop extends Step ctx (exitPart short) s where
  live : s.ms = none
  ret : canonical (s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64)) = true

#print axioms block_exit
theorem reported (short : Bool) (s : Cpu) (live : s.ms = none) :
    let u := execute (report short) s
    u.regs.get .rax = code short ∧ u.ms = none ∧ u.mem = s.mem ∧ u.regs.get .rsp = s.regs.get .rsp ∧
      u.flags.df = s.flags.df ∧ u.rip = s.rip + 5#64 := by
  cases short <;> simp only [execute,report,reportShort,Crypto.Kzg.BatchImages.X86_64.Lengths.report,
    Bool.false_eq_true,if_true,if_false,List.foldl_cons,List.foldl_nil,
    step_mov_reg_imm _ _ _ (show Live s from live)]
  all_goals exact ⟨rfl,live,trivial,rfl,trivial,trivial⟩

#print axioms reported

structure Returned (short : Bool) (s t : Cpu) : Prop where
  status : t.regs.get .rax = code short
  live : t.ms = none
  df : t.flags.df = s.flags.df
  stack : t.regs.get .rsp = s.regs.get .rsp + 104#64 + 56#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64)
  mem : t.mem = s.mem
  saved : ∀ j : Fin 6, t.regs.get (Crypto.X86_64.savedReg j) =
    s.mem.readSize .q (s.regs.get .rsp + 104#64 + BitVec.ofNat 64 (8 * (5 - j.val)))

variable {short : Bool} {ctx : Context} {s t : Cpu}

theorem Early.result (h : Early ctx short s) : Returned short s (cpu (exitPart short) s) := by
  obtain ⟨value,live,ram,stack,dir,_⟩ := reported short s h.live
  have done := leave_effect .blob (execute (report short) s) live (by rw [ram,stack];exact h.ret)
  rw [ram,stack,dir,value] at done
  unfold cpu
  rw [block_exit]
  rw [execute_append]
  obtain ⟨val,alive,df,sp,pc,mem,slots⟩ := done
  exact ⟨val,alive,df,sp,pc,mem,slots⟩

theorem Early.run (h : Early ctx short s) :
    LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s
      (log (exitPart short) s) (cpu (exitPart short) s) :=
  h.toStep.run

theorem Early.trace (h : Early ctx short s) (g : Early ctx short t) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    log (exitPart short) s = log (exitPart short) t := by
  obtain ⟨_,ls,_,ss,_,ps⟩ := reported short s h.live
  obtain ⟨_,lt,_,st,_,pt⟩ := reported short t g.live
  have eq : observations (report short) s = observations (report short) t := by
    have head (u : Cpu) : observations (report short) u =
        [(u.rip,if short then reportShort else Crypto.Kzg.BatchImages.X86_64.Lengths.report,[])] := by
      cases short <;> rfl
    rw [head,head,h.pc,g.pc]
  have logs (u : Cpu) : log (exitPart short) u = observations (block (exitPart short)) u := by cases short <;> rfl
  rw [logs,logs,block_exit,Crypto.BlsG1Neg.X86_64.observations_append,
    Crypto.BlsG1Neg.X86_64.observations_append,eq,Reject.return_events _ ls,Reject.return_events _ lt,
    ps,pt,ss,st,h.pc,g.pc,sp]

#print axioms Early.result
#print axioms Early.run
#print axioms Early.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
