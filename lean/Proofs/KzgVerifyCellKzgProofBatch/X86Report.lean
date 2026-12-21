import Proofs.KzgVerifyCellKzgProofBatch.X86Waiting

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.X86_64 (reportShort report cellJump leave jump_effect)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.BatchImages.X86_64 (report_effect)

def mark (small : Bool) (s : Cpu) := execute (code (failure small)) s
def reportLog (small : Bool) (s : Cpu) := rangeEvents (code (failure small)) s

variable {c : Context} {s t : Cpu} {small : Bool}

theorem reported (pc : t.rip = c.base + BitVec.ofNat 64 (offset (failure small)))
    (live : t.ms = none) (can : canonical (c.base + 2327#64) = true) :
    let u := mark small t
    u.rip = c.base + 2327#64 ∧ u.regs.get .rsp = t.regs.get .rsp ∧ u.mem = t.mem ∧ u.ms = none := by
  cases small
  · change t.rip = c.base + 2352#64 at pc
    have target : canonical (t.rip - 25#64) = true := by
      rw [pc,show c.base + 2352#64 - 25#64 = c.base + 2327#64 by bv_omega]
      exact can
    obtain ⟨_,pos,sp,mem,ok,_⟩ := CountChecks.restore_effect t live target
    refine ⟨?_,sp,mem,ok⟩
    change (CountChecks.restore t).rip = _
    rw [pos,pc]
    bv_omega
  · change t.rip = c.base + 2345#64 at pc
    obtain ⟨_,pos,mem,ok⟩ := report_effect t live
    have addr : (report t).rip - 23#64 = c.base + 2327#64 := by
      rw [pos,pc]
      bv_omega
    have eq : mark true t = {report t with rip := (report t).rip - 23#64} :=
      jump_effect (report t) ok (by rwa [addr])
    dsimp only
    rw [eq]
    refine ⟨addr,?_,mem,ok⟩
    rw [report,reportShort,step_mov_reg_imm .d .rax _ (show Live t from live)]
    rfl

theorem reportSame (small : Bool) (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    reportLog small s = reportLog small t := by
  cases small <;> simp only [reportLog,failure,code,if_true,if_false,Bool.false_eq_true,
    CountChecks.errorOps,BatchImages.X86_64.Lengths.report,reportShort,rangeEvents]
  all_goals
    rw [step_mov_reg_imm .d .rax _ (show Live s from ls),
      step_mov_reg_imm .d .rax _ (show Live t from lt)]
    simp only [pc]
    rfl

#print axioms reported
#print axioms reportSame
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks
