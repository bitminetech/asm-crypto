import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceGates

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
open Crypto.Kzg.BatchImages.RISCV64 (reportShort)
open Crypto.AES128CTR.RISCV64 (observations_append runDecoded)
open Crypto.Poly1305.RISCV64 (savedOffset)

open Records (Context)

def exitPart (short : Bool) : Part := if short then .short else .bad
def code (short : Bool) : BitVec 64 := if short then 1 else 15
def report (short : Bool) : List Op :=
  [if short then reportShort else Crypto.Kzg.BatchImages.RISCV64.Lengths.report]

theorem block_exit (short : Bool) : block (exitPart short) = report short ++ leave .blob := by
  cases short <;> rfl

structure Early (ctx : Context) (short : Bool) (s : CPU) : Prop extends Step ctx (exitPart short) s

#print axioms block_exit
theorem reported (short : Bool) (s : CPU) :
    let u := execute (report short) s
    u.reg 10 = code short ∧ u.mem = s.mem ∧ u.reg 2 = s.reg 2 ∧ u.pc = s.pc + 2#64 := by
  cases short <;> simp (config := {decide := true}) [report,code,reportShort,Crypto.Kzg.BatchImages.RISCV64.Lengths.report,
    execute,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg]

#print axioms reported

structure Returned (short : Bool) (s t : CPU) : Prop where
  status : t.reg 10 = code short
  stack : t.reg 2 = s.reg 2 + 160#64
  pc : t.pc = s.mem.read64 (s.reg 2 + 48#64) &&& ~~~(1#64)
  mem : t.mem = s.mem
  saved : ∀ slot ∈ frameSlots, t.reg slot.register =
    s.mem.read64 (s.reg 2 + savedOffset 48 slot)

variable {short : Bool} {ctx : Context} {s t : CPU}

theorem Early.result (_h : Early ctx short s) : Returned short s (cpu (exitPart short) s) := by
  obtain ⟨value,ram,stack,_⟩ := reported short s
  have done := leave_effect .blob (execute (report short) s)
  unfold cpu
  rw [block_exit]
  rw [execute_append]
  obtain ⟨val,sp,pc,mem,slots⟩ := done
  rw [stack] at sp pc
  rw [ram] at pc
  refine ⟨val.trans value,sp,pc,mem.trans ram,?_⟩
  intro slot member
  rw [slots slot member,ram,frameSlotAddress]
  change (execute (report short) s).reg 2#5 = s.reg 2 at stack
  rw [stack]
  rfl

theorem Early.run (h : Early ctx short s) :
    Path ctx.profile ctx.base s
      (log (exitPart short) s) (cpu (exitPart short) s) :=
  h.toStep.run

theorem Early.trace (h : Early ctx short s) (g : Early ctx short t) (sp : s.reg 2 = t.reg 2) :
    log (exitPart short) s = log (exitPart short) t := by
  have head : observations ((report short).map lower) s = observations ((report short).map lower) t := by
    cases short <;> exact congrArg (fun q => [[Access.fetch q 2]]) (h.pc.trans g.pc.symm)
  have eq : (runDecoded ((report short).map lower) s).reg 2#5 =
      (runDecoded ((report short).map lower) t).reg 2#5 :=
    (reported short s).2.2.1.trans (sp.trans (reported short t).2.2.1.symm)
  have next : (runDecoded ((report short).map lower) s).pc = (runDecoded ((report short).map lower) t).pc :=
    (reported short s).2.2.2.trans ((congrArg (· + 2#64) (h.pc.trans g.pc.symm)).trans (reported short t).2.2.2.symm)
  rw [log,log,block_exit,List.map_append,observations_append,observations_append,head,
    Reject.return_events _ _ next eq]

#print axioms Early.result
#print axioms Early.run
#print axioms Early.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
