import Proofs.BlsG1AddAffine.X86ADXDecisions
import Proofs.BlsG1Add.X86StandardProbeTrace

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Add.Standard.X86_64 (repeatScan scan_facts scan_repeat_public clear_register)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

private theorem same_observers (ops : List Instr) (s : Cpu) :
    wrapperEvents ops s = BlsG1Add.Standard.X86_64.wrapperEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [wrapperEvents,BlsG1Add.Standard.X86_64.wrapperEvents,ih]

theorem test_public (test : Test) {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (first : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents test.body s = wrapperEvents test.body t := by
  let setupS := execute test.setup s
  let setupT := execute test.setup t
  obtain ⟨_,leftS,rightS,_,liveS,pcS,_⟩ := setup_effect test s ls
  obtain ⟨_,leftT,rightT,_,liveT,pcT,_⟩ := setup_effect test t lt
  have beginPC : setupS.rip = setupT.rip := by rw [pcS,pcT,pc]
  have loadLeft : setupS.regs.get .rcx = setupT.regs.get .rcx := by rw [leftS,leftT,first]
  have loadRight (h : test.compares = true) : setupS.regs.get .rdx = setupT.regs.get .rdx := by
    rw [rightS h,rightT h,sp]
  have setupTrace : wrapperEvents test.setup s = wrapperEvents test.setup t := by
    cases test <;>
      simp (config := {decide := true}) [Test.setup,Test.coordinate,Test.slot,Test.compares,wrapperEvents,
        lea_reg,clear_register,zeroResult,ls,lt,pc,Regs.get_set_ne,
        Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
        Crypto.X86_64.operandAccess]
  have scans : wrapperEvents (repeatScan test.compares 6) setupS = wrapperEvents (repeatScan test.compares 6) setupT := by
    rw [same_observers,same_observers]
    exact scan_repeat_public test.compares beginPC loadLeft loadRight liveS liveT 6
  let left := execute (repeatScan test.compares 6) setupS
  let right := execute (repeatScan test.compares 6) setupT
  have scanS := scan_facts test.compares setupS liveS 6
  have scanT := scan_facts test.compares setupT liveT 6
  have samePC : left.rip = right.rip := by rw [scanS.pc,scanT.pc,beginPC]
  have last (u : Cpu) (live : u.ms = none) :
      wrapperEvents [testResult,test.branch] u = [(u.rip,testResult,[]),(u.rip+3#64,test.branch,[])] := by
    simp only [wrapperEvents,testResult,step_test_reg_reg _ _ _ live]
    cases test <;> rfl
  unfold Test.body
  simp only [wrapper_events_append,Crypto.Poly1305.X86_64.execute_append]
  change _ = _
  rw [setupTrace,scans,last left scanS.live,last right scanT.live,samePC]

end Crypto.BlsG1AddAffine.X86_64.ADX
