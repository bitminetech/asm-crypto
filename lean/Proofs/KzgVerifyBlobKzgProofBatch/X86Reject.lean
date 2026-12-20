import Proofs.KzgVerifyBlobKzgProofBatch.X86Replay
import Proofs.KzgVerifyBlobKzgProofBatch.Failure
import Proofs.KzgBatchImages.X86Return
import Proofs.BlsAggregate.X86Gate

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 42000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

def lowTest : Instr := ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩
def lowResult (s : Cpu) :=
  (s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.regs.get .rax)) s.undefBit.1 s.flags)).setRip
    (s.rip + 2#64)

theorem low_effect (s : Cpu) (live : s.ms = none) : step lowTest s = lowResult s := by
  simp [lowTest,lowResult,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.getReg]

def test : Check → List Instr
  | .commitment => [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 2076,6⟩]
  | .parse => [lowTest,⟨.jcc .ne 1986,6⟩]
  | .proof => [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 1921,6⟩]

def report : Check → List Instr
  | .parse => []
  | .commitment => [⟨.mov .d (.reg .rax) (.imm 13), 5⟩]
  | .proof => [⟨.mov .d (.reg .rax) (.imm 14), 5⟩]

def exitOps (k : Check) := report k ++ leave .blob

theorem checked (adx : Bool) (k : Check) :
    checkFragmentIn (bytes adx) (x86Failure k).pc (test k) = true ∧
    checkFragmentIn (bytes adx) (x86Failure k).fail (exitOps k) = true := by
  cases adx <;> cases k <;> decide +kernel

def tested (k : Check) (s : Cpu) :=
  { (if k = Check.parse then lowResult s else parseTested s) with
    rip := s.rip + if s.regs.get .rax = 0 then (if k = Check.parse then 8#64 else 9#64)
           else (x86Failure k).delta }

theorem gate (k : Check) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (x86Failure k).delta) = true)
    (raw : s.regs.get .rax = 0 ∨ s.regs.get .rax = k.raw) :
    execute (test k) s = tested k s := by
  have condition : Cc.ne.eval (parseTested s).flags = !(s.regs.get .rax == 0#64) := by
    simp [parseTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
  cases k <;> simp only [test,execute,List.foldl_cons,List.foldl_nil,parse_test _ live,low_effect _ live]
  case parse =>
    rw [step_jcc _ _ (by exact live) (fun _ => by simp only [lowResult,Cpu.setRip,BitVec.add_assoc];exact target)]
    rcases raw with ok | bad <;> simp (config := {decide := true}) [*,tested,lowResult,Cc.eval,
      Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Check.raw,x86Failure,FailureSite.delta,BitVec.add_assoc]
  all_goals
    rw [step_jcc _ _ (by exact live) (fun _ => by simp only [parseTested,BitVec.add_assoc];exact target)]
    rw [condition]
    simp only [tested,parseTested,BitVec.add_assoc]
    by_cases h : s.regs.get .rax = 0#64 <;> simp [h,x86Failure,FailureSite.delta]

theorem gate_log (k : Check) (s : Cpu) (live : s.ms = none) :
    observations (test k) s = record s.rip (test k) [[],[]] := by
  cases k <;> simp only [test,observations,record,parse_test _ live,low_effect _ live] <;> rfl

theorem reported (k : Check) (s : Cpu) (raw : s.regs.get .rax = k.raw) (live : s.ms = none) :
    let u := execute (report k) s
    u.regs.get .rax = k.code ∧ u.ms = none ∧ u.mem = s.mem ∧ u.regs.get .rsp = s.regs.get .rsp ∧
      u.flags.df = s.flags.df := by
  cases k
  case parse => exact ⟨raw,live,rfl,rfl,rfl⟩
  all_goals simp only [execute,report,List.foldl_cons,List.foldl_nil,step_mov_reg_imm _ _ _ (show Live s from live)]
  all_goals exact ⟨rfl,live,trivial,rfl,trivial⟩

def out (k : Check) (s : Cpu) := execute (exitOps k) (tested k s)

theorem rejected {k : Check} {v : Input} {i : Nat} {a : Batch} (fail : Failed v i a k)
    (adx : Bool) (base : Val) (rights : Authority) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (x86Failure k).pc)
    (image : loaded (bytes adx) base s) (entry : CodeAuthority (bytes adx) base rights)
    (live : s.ms = none) (raw : s.regs.get .rax = k.raw)
    (grants : DataGrants rights (exitOps k) (tested k s))
    (target : canonical (s.rip + (x86Failure k).delta) = true)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64)) = true) :
    let t := out k s
    Replay decodeChunk (bytes adx) base rights s (test k) (observations (test k) s) (tested k s) ∧
    Replay decodeChunk (bytes adx) base rights (tested k s) (exitOps k)
      (observations (exitOps k) (tested k s)) t ∧
    reference v = (t.regs.get .rax,none) ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rsp = s.regs.get .rsp + 104#64 + 56#64 ∧
    t.rip = s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64) ∧ t.mem = s.mem ∧
    ∀ j : Fin 6, t.regs.get (Crypto.X86_64.savedReg j) =
      s.mem.readSize .q (s.regs.get .rsp + 104#64 + BitVec.ofNat 64 (8 * (5 - j.val))) := by
  let u := tested k s
  let w := execute (report k) u
  have atExit : u.rip = base + BitVec.ofNat 64 (x86Failure k).fail := by
    simp only [u,tested,raw,if_neg k.nonzero.1,pc,BitVec.add_assoc]
    cases k <;> rfl
  have ok : u.ms = none := by cases k <;> exact live
  have noAccess : DataGrants rights (test k) s := by
    cases k <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have path := gate k s live target (.inr raw)
  obtain ⟨_,first⟩ := wrapper_replay_image (checked adx k).1 pc image entry noAccess (by rw [path]; exact ok)
  rw [replay_observes first,path] at first
  obtain ⟨value,alive,mem,sp,df⟩ := reported k u (by cases k <;> exact raw) ok
  have same : w.mem = s.mem := mem.trans (by cases k <;> rfl)
  have stack : w.regs.get .rsp = s.regs.get .rsp := sp.trans (by cases k <;> rfl)
  have dir : w.flags.df = s.flags.df := df.trans (by cases k <;> rfl)
  have endRun := leave_effect .blob w alive (by rw [same,stack]; exact ret)
  have eq : out k s = execute (leave .blob) w := by
    unfold out exitOps
    rw [execute_append]
  rw [same,stack,dir,show w.regs.get .rax = k.code from value] at endRun
  obtain ⟨_,last⟩ := wrapper_replay_image (checked adx k).2 atExit
    (by cases k <;> exact image) entry grants (show (out k s).ms = none by rw [eq]; exact endRun.2.1)
  rw [replay_observes last] at last
  dsimp only
  refine ⟨first,last,?_⟩
  rw [eq,endRun.1]
  exact ⟨fail.answer,endRun.2⟩

#print axioms checked
#print axioms gate
#print axioms gate_log
#print axioms reported
#print axioms rejected
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject
