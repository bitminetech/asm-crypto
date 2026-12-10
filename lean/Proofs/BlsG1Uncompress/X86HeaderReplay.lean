import Proofs.BlsG1Uncompress.X86ReplayBridge

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

private theorem header_grants (test : HeaderTest) (s : Cpu) (rights : Authority) :
    DataGrants rights [test.check, test.branch] s := by
  cases test <;> simp [DataGrants, HeaderTest.check, HeaderTest.branch, HeaderTest.condition,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem header_linked {base : Val} {rights : Authority} (test : HeaderTest) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 test.offset) (image : loaded x86Instructions base s)
    (entry : CodeAuthority x86Instructions base rights) (live : s.ms = none)
    (target : canonical (s.rip + 13#64 + test.displacement) = true) :
    ∃ events, LinkedReplay (wrapperFamily base) rights s events (execute [test.check, test.branch] s) ∧
      HeaderRoute s (execute [test.check, test.branch] s) test ∧
      events = observations [test.check, test.branch] s := by
  have route := follow_header_test test s live target
  obtain ⟨events, run⟩ := wrapper_replay (header_branch_checked test) pc image entry
    (header_grants test s rights) route.live
  exact ⟨events, replay_linked run, route, replay_observes run⟩

private theorem header_observations (test : HeaderTest) (s : Cpu) (live : s.ms = none) :
    observations [test.check, test.branch] s =
      [(s.rip, test.check, []), (s.rip + 7#64, test.branch, [])] := by
  cases test <;> simp [observations, HeaderTest.check, HeaderTest.branch, HeaderTest.condition,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic, Flags.sub,
    Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, Oracle.draw]

theorem paired_header_linked {base : Val} {rightsA rightsB : Authority} (test : HeaderTest) (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 test.offset) (pcB : b.rip = base + BitVec.ofNat 64 test.offset)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none) (sameHeader : a.regs.get .r12 = b.regs.get .r12)
    (targetA : canonical (a.rip + 13#64 + test.displacement) = true)
    (targetB : canonical (b.rip + 13#64 + test.displacement) = true) :
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute [test.check, test.branch] a) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute [test.check, test.branch] b) ∧
      HeaderRoute a (execute [test.check, test.branch] a) test ∧
      HeaderRoute b (execute [test.check, test.branch] b) test ∧
      (execute [test.check, test.branch] a).rip = (execute [test.check, test.branch] b).rip := by
  obtain ⟨ea, pathA, routeA, eventsA⟩ := header_linked test a pcA imageA entryA aliveA targetA
  obtain ⟨eb, pathB, routeB, eventsB⟩ := header_linked test b pcB imageB entryB aliveB targetB
  have samePc : a.rip = b.rip := pcA.trans pcB.symm
  have sameEvents : ea = eb := by
    rw [eventsA, eventsB, header_observations test a aliveA, header_observations test b aliveB, samePc]
  have sameNext : (execute [test.check, test.branch] a).rip = (execute [test.check, test.branch] b).rip := by
    rw [routeA.pc, routeB.pc, samePc, sameHeader]
  exact ⟨ea, pathA, sameEvents.symm ▸ pathB, routeA, routeB, sameNext⟩

end Crypto.BlsG1Uncompress.X86_64
