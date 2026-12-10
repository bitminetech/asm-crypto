import Proofs.BlsG1Uncompress.X86ProfileWrapper
import Proofs.BlsG1Uncompress.X86SignBranch

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

def selectSignCode := signPrepare ++ [signCompare, signBranch]

theorem sign_profile_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0x20f selectSignCode = true := by
  cases fast <;> decide +kernel

theorem select_sign_path (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 134#64) = true) :
    let out := execute selectSignCode s
    out.rip = s.rip + (if ((s.regs.get .r12 >>> (5 : Nat)) &&& 1#64) =
      s.mem.readSize .q (s.regs.get .rsp + 192#64) then 134#64 else 19#64) ∧
    out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  let before := execute signPrepare s
  have prep := prepare_sign s live
  have dest : canonical (before.rip + 125#64) = true := by
    rw [prep.pc, BitVec.add_assoc]; exact target
  have branch := route_sign before prep.live dest
  dsimp only
  rw [show execute selectSignCode s = execute [signCompare, signBranch] before by
    simp only [selectSignCode, execute, List.foldl_append, before]]
  refine ⟨?_, branch.memory.trans prep.memory, ?_, branch.live⟩
  · rw [branch.pc, prep.bit, prep.memory, prep.stack, prep.pc]
    split <;> bv_omega
  · rw [branch.registers, prep.stack]

private theorem sign_control_image (s : Cpu) (live : s.ms = none) :
    let ready := execute signPrepare s
    (step signCompare ready).rip = s.rip + 17#64 := by
  let ready := execute signPrepare s
  have prep := prepare_sign s live
  have active : ready.ms = none := prep.live
  have next : (step signCompare ready).rip = ready.rip + 8#64 := by
    simp [signCompare, step, Cpu.stopped, active, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.setFlags, Cpu.setRip, fromReg]
  change (step signCompare ready).rip = _
  rw [next, show ready.rip = _ from prep.pc, BitVec.add_assoc]; rfl

private theorem select_sign_events (s : Cpu) (live : s.ms = none) :
    observations selectSignCode s =
    [(s.rip, signMove, []), (s.rip + 3#64, signShift, []), (s.rip + 6#64, signMask, []),
      (s.rip + 9#64, signCompare, [⟨false, s.regs.get .rsp + 192#64, 8⟩]),
      (s.rip + 17#64, signBranch, [])] := by
  have prep := prepare_sign s live
  have control : (step signCompare (execute signPrepare s)).rip = s.rip + 17#64 := sign_control_image s live
  have first : observations signPrepare s =
      [(s.rip, signMove, []), (s.rip + 3#64, signShift, []), (s.rip + 6#64, signMask, [])] := by
    simp (config := {decide := true}) [signPrepare, signMove, signShift, signMask, observations,
      Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.undefBit,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, BitVec.add_assoc, Flags.shiftCount]
  rw [selectSignCode, Crypto.BlsG1Neg.X86_64.observations_append, first]
  have tail : observations [signCompare, signBranch] (execute signPrepare s) =
      [((execute signPrepare s).rip, signCompare,
        [⟨false, (execute signPrepare s).regs.get .rsp + 192#64, 8⟩]),
        ((step signCompare (execute signPrepare s)).rip, signBranch, [])] := by
    simp [observations, signCompare, signBranch, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]
  rw [tail, prep.pc, prep.stack, control]; rfl

private theorem select_sign_grants (s : Cpu) (rights : Authority) (live : s.ms = none)
    (read : ∀ p, DataByte ⟨false, s.regs.get .rsp + 192#64, 8⟩ p → canonical p = true ∧ rights.readable p) :
    DataGrants rights selectSignCode s := by
  have stack := (prepare_sign s live).stack
  change DataGrants rights [signMove, signShift, signMask, signCompare, signBranch] s
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ?_, ⟨[], rfl, by simp⟩, trivial⟩
  change ∃ data, Crypto.BlsFpNeg.X86_64.localAccesses (execute signPrepare s) signCompare = some data ∧ _
  refine ⟨[⟨false, s.regs.get .rsp + 192#64, 8⟩], ?_, ?_⟩
  · simp [signCompare, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, stack]
  · intro access member p hit
    obtain rfl := List.mem_singleton.mp member
    exact read p hit

theorem select_sign_paired (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x20f#64) (pcB : b.rip = base + 0x20f#64)
    (liveA : a.ms = none) (liveB : b.ms = none) (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (codeA : loaded (profileWrapperBytes fast) base a) (codeB : loaded (profileWrapperBytes fast) base b)
    (grantA : CodeAuthority (profileWrapperBytes fast) base rightsA)
    (grantB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (target : canonical (base + 0x295#64) = true)
    (readA : ∀ p, DataByte ⟨false, a.regs.get .rsp + 192#64, 8⟩ p → canonical p = true ∧ rightsA.readable p)
    (readB : ∀ p, DataByte ⟨false, b.regs.get .rsp + 192#64, 8⟩ p → canonical p = true ∧ rightsB.readable p) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute selectSignCode a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute selectSignCode b) ∧ events.length ≤ 100 := by
  have targetA : canonical (a.rip + 134#64) = true := by rw [pcA, BitVec.add_assoc]; exact target
  have targetB : canonical (b.rip + 134#64) = true := by rw [pcB, BitVec.add_assoc]; exact target
  obtain ⟨eventsA, pathA⟩ := wrapper_replay_image (sign_profile_checked fast) pcA codeA grantA
    (select_sign_grants a rightsA liveA readA) (select_sign_path a liveA targetA).2.2.2
  obtain ⟨eventsB, pathB⟩ := wrapper_replay_image (sign_profile_checked fast) pcB codeB grantB
    (select_sign_grants b rightsB liveB readB) (select_sign_path b liveB targetB).2.2.2
  have matching : eventsA = eventsB := by
    rw [replay_observes pathA, replay_observes pathB, select_sign_events a liveA, select_sign_events b liveB,
      pcA, pcB, sameStack]
  exact ⟨eventsA, profile_wrapper_linked pathA, profile_wrapper_linked (matching.symm ▸ pathB), by
    rw [replay_observes pathA, wrapper_observations_length]
    decide +kernel⟩

end Crypto.BlsG1Uncompress.X86_64
