import Proofs.BlsCoreVerifyPoint.X86Release
import Proofs.BlsCoreVerifyPoint.X86Arrival
import Proofs.BlsCoreVerifyPoint.X86ArgumentReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.X86_64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Baseline (Address)
open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)


def statusOffset (second : Bool) : Nat := if second then 397 else 51
def statusTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def statusBranch (second : Bool) : Instr :=
  if second then ⟨.jcc .ne 265, 6⟩ else ⟨.jcc .ne 611, 6⟩
def rootCheck (second : Bool) := [statusTest,statusBranch second]
def rootTarget (second : Bool) : Val := if second then 274 else 620
def rootAdvance (second : Bool) (status : Val) : Val :=
  if second then (if status = 0 then 9 else 274) else (if status = 0 then 9 else 620)

structure Routed (second : Bool) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + rootAdvance second (s.regs.get .rax)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem route_status (second : Bool) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + rootTarget second) = true) :
    Routed second s (execute (rootCheck second) s) := by
  let mid := step statusTest s
  have facts : mid.rip = s.rip + 3#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.ne.eval mid.flags = !(s.regs.get .rax == 0#64) ∧ Cc.e.eval mid.flags = (s.regs.get .rax == 0#64) := by
    simp [mid, statusTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]
  obtain ⟨pos, regs, mem, alive, ne, eq⟩ := facts
  change Routed second s (step (statusBranch second) mid)

  cases second <;> by_cases zero : s.regs.get .rax = 0#64
  · have transition : step (statusBranch false) mid = {mid with rip := mid.rip + 6#64} := by
      simp [statusBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRip,Op.lockIllegal]
    rw [transition]
    refine ⟨?_,regs,mem,alive⟩
    simp [rootAdvance,zero,pos,BitVec.add_assoc]
  · have taken : canonical (mid.rip + 617#64) = true := by
      rw [pos,BitVec.add_assoc]
      exact target
    have transition : step (statusBranch false) mid = {mid with rip := mid.rip + 617#64} := by
      simp [statusBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRipChecked,
        Op.lockIllegal,BitVec.add_assoc,taken]
    rw [transition]
    refine ⟨?_,regs,mem,alive⟩
    simp [rootAdvance,zero,pos,BitVec.add_assoc]
  · have transition : step (statusBranch true) mid = {mid with rip := mid.rip + 6#64} := by
      simp [statusBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRip,Op.lockIllegal]
    rw [transition]
    refine ⟨?_,regs,mem,alive⟩
    simp [rootAdvance,zero,pos,BitVec.add_assoc]
  · have taken : canonical (mid.rip + 271#64) = true := by
      rw [pos,BitVec.add_assoc]
      exact target
    have transition : step (statusBranch true) mid = {mid with rip := mid.rip + 271#64} := by
      simp [statusBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRipChecked,
        Op.lockIllegal,BitVec.add_assoc,taken]
    rw [transition]
    refine ⟨?_,regs,mem,alive⟩
    simp [rootAdvance,zero,pos,BitVec.add_assoc]

theorem status_checked (fast second : Bool) : checkFragment fast (statusOffset second) (rootCheck second) = true := by
  cases fast <;> cases second <;> decide +kernel

private theorem status_grants (second : Bool) (rights : Authority) (s : Cpu) :
    DataGrants rights (rootCheck second) s := by
  cases second <;> simp [rootCheck, statusBranch, statusTest, DataGrants,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem status_observations (second : Bool) (s : Cpu) (live : s.ms = none) :
    observations (rootCheck second) s = [(s.rip, statusTest, []), (s.rip + 3#64, statusBranch second, [])] := by
  cases second <;> simp [rootCheck, statusBranch, statusTest, observations,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip]

theorem status_paired (fast : Bool) (second : Bool) {base : Val}
    {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 (statusOffset second)) (pcB : b.rip = base + BitVec.ofNat 64 (statusOffset second))
    (liveA : a.ms = none) (liveB : b.ms = none)
    (imageA : loaded (bytes fast) base a) (imageB : loaded (bytes fast) base b)
    (codeA : CodeAuthority (bytes fast) base rightsA)
    (codeB : CodeAuthority (bytes fast) base rightsB)
    (target : canonical (base + 671#64) = true) :
    let x := execute (rootCheck second) a
    let y := execute (rootCheck second) b
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events x ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events y ∧ Routed second a x ∧ Routed second b y ∧ events.length = 2 := by
  have addr : BitVec.ofNat 64 (statusOffset second) + rootTarget second = 671#64 := by
    cases second <;> decide +kernel
  have targetA : canonical (a.rip + rootTarget second) = true := by
    rw [pcA, BitVec.add_assoc, addr]; exact target
  have targetB : canonical (b.rip + rootTarget second) = true := by
    rw [pcB, BitVec.add_assoc, addr]; exact target
  have checked := status_checked fast second
  have routeA := route_status second a liveA targetA
  have routeB := route_status second b liveB targetB
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image checked pcA imageA codeA
    (status_grants second rightsA a) routeA.live
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image checked pcB imageB codeB
    (status_grants second rightsB b) routeB.live
  have same : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB, status_observations second a liveA,
      status_observations second b liveB, pcA, pcB]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (same.symm ▸ runB), routeA, routeB, by rw [replay_observes runA, status_observations second a liveA]; rfl⟩

#print axioms route_status
#print axioms status_checked
#print axioms status_observations
#print axioms status_paired

end Crypto.BlsCoreVerifyPoint.X86_64.Wrapper
