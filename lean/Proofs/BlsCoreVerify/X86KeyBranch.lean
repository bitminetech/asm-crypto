import Proofs.BlsCoreVerify.X86Release
import Proofs.BlsCoreVerify.X86Arrival
import Proofs.BlsCoreVerify.X86ArgumentReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerify.X86_64.Wrapper.Key

open Crypto.BlsCoreVerify.Image
open Crypto.Baseline (Address)
open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)


def statusOffset : Nat := 102
def statusTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def statusBranch : Instr :=
  ⟨.jcc .ne 322, 6⟩
def rootCheck := [statusTest,statusBranch]
def rootTarget : Val := 331
def rootAdvance (status : Val) : Val :=
  if status = 0 then 9 else 331

structure Routed (s t : Cpu) : Prop where
  pc : t.rip = s.rip + rootAdvance (s.regs.get .rax)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem route_status (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + rootTarget) = true) :
    Routed s (execute (rootCheck) s) := by
  let mid := step statusTest s
  have facts : mid.rip = s.rip + 3#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.ne.eval mid.flags = !(s.regs.get .rax == 0#64) ∧ Cc.e.eval mid.flags = (s.regs.get .rax == 0#64) := by
    simp [mid, statusTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]
  obtain ⟨pos, regs, mem, alive, ne, eq⟩ := facts
  change Routed s (step (statusBranch) mid)

  by_cases zero : s.regs.get .rax = 0#64
  · have transition : step (statusBranch) mid = {mid with rip := mid.rip + 6#64} := by
      simp [statusBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRip,Op.lockIllegal]
    rw [transition]
    refine ⟨?_,regs,mem,alive⟩
    simp [rootAdvance,zero,pos,BitVec.add_assoc]
  · have taken : canonical (mid.rip + 328#64) = true := by
      rw [pos,BitVec.add_assoc]
      exact target
    have transition : step (statusBranch) mid = {mid with rip := mid.rip + 328#64} := by
      simp [statusBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRipChecked,
        Op.lockIllegal,BitVec.add_assoc,taken]
    rw [transition]
    refine ⟨?_,regs,mem,alive⟩
    simp [rootAdvance,zero,pos,BitVec.add_assoc]

theorem status_checked (fast : Bool) : checkFragment fast (statusOffset) (rootCheck) = true := by
  cases fast <;> decide +kernel

private theorem status_grants (rights : Authority) (s : Cpu) :
    DataGrants rights (rootCheck) s := by
  simp [rootCheck, statusBranch, statusTest, DataGrants,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem status_observations (s : Cpu) (live : s.ms = none) :
    observations (rootCheck) s = [(s.rip, statusTest, []), (s.rip + 3#64, statusBranch, [])] := by
  simp [rootCheck, statusBranch, statusTest, observations,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip]

theorem status_paired (fast : Bool) {base : Val}
    {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 (statusOffset)) (pcB : b.rip = base + BitVec.ofNat 64 (statusOffset))
    (liveA : a.ms = none) (liveB : b.ms = none)
    (imageA : loaded (bytes fast) base a) (imageB : loaded (bytes fast) base b)
    (codeA : CodeAuthority (bytes fast) base rightsA)
    (codeB : CodeAuthority (bytes fast) base rightsB)
    (target : canonical (base + 433#64) = true) :
    let x := execute (rootCheck) a
    let y := execute (rootCheck) b
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events x ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events y ∧ Routed a x ∧ Routed b y ∧ events.length = 2 := by
  have addr : BitVec.ofNat 64 (statusOffset) + rootTarget = 433#64 := by
    decide +kernel
  have targetA : canonical (a.rip + rootTarget) = true := by
    rw [pcA, BitVec.add_assoc, addr]; exact target
  have targetB : canonical (b.rip + rootTarget) = true := by
    rw [pcB, BitVec.add_assoc, addr]; exact target
  have checked := status_checked fast
  have routeA := route_status a liveA targetA
  have routeB := route_status b liveB targetB
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image checked pcA imageA codeA
    (status_grants rightsA a) routeA.live
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image checked pcB imageB codeB
    (status_grants rightsB b) routeB.live
  have same : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB, status_observations a liveA,
      status_observations b liveB, pcA, pcB]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (same.symm ▸ runB), routeA, routeB, by rw [replay_observes runA, status_observations a liveA]; rfl⟩

#print axioms route_status
#print axioms status_checked
#print axioms status_observations
#print axioms status_paired

end Crypto.BlsCoreVerify.X86_64.Wrapper.Key
