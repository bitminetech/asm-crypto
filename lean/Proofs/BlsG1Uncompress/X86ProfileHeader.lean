import Proofs.BlsG1Uncompress.X86CaptureReplay
import Proofs.BlsG1Uncompress.X86HeaderDispatch
import Proofs.BlsG1Uncompress.X86ProfileWrapper

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

theorem profile_capture_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0 capture = true := by
  cases fast <;> decide +kernel

theorem profile_read_header_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0x17 [readHeader] = true := by
  cases fast <;> decide +kernel

theorem profile_header_branch_checked (fast : Bool) (test : HeaderTest) :
    checkFragmentIn (profileWrapperBytes fast) test.offset [test.check, test.branch] = true := by
  cases fast <;> cases test <;> decide +kernel

theorem profile_capture_linked (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0#64) (image : loaded (profileWrapperBytes fast) base s)
    (entry : CodeAuthority (profileWrapperBytes fast) base rights) (live : s.ms = none)
    (grants : DataGrants rights capture s) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rights s events (execute capture s) ∧
      events = captureEvents s.rip (s.regs.get .rsp) ∧ Captured s (execute capture s) ∧
      loaded (profileWrapperBytes fast) base (execute capture s) := by
  have result := capture_effect s live
  obtain ⟨events, run⟩ := wrapper_replay_image (profile_capture_checked fast) pc image entry grants result.live
  exact ⟨events, profile_wrapper_linked run, (replay_observes run).trans (capture_events s live), result,
    (profile_wrapper_linked run).keeps_code ⟨entry.code, entry.separate⟩ image⟩

theorem profile_paired_capture_linked (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0#64) (pcB : b.rip = base + 0#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none) (stack : a.regs.get .rsp = b.regs.get .rsp)
    (grantsA : DataGrants rightsA capture a) (grantsB : DataGrants rightsB capture b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute capture a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute capture b) ∧
      Captured a (execute capture a) ∧ Captured b (execute capture b) ∧
      loaded (profileWrapperBytes fast) base (execute capture a) ∧ loaded (profileWrapperBytes fast) base (execute capture b) ∧ events.length = 9 := by
  obtain ⟨ea, runA, evA, ca, ia⟩ := profile_capture_linked fast a pcA imageA entryA liveA grantsA
  obtain ⟨eb, runB, evB, cb, ib⟩ := profile_capture_linked fast b pcB imageB entryB liveB grantsB
  have equal : ea = eb := by rw [evA, evB, pcA, pcB, stack]
  exact ⟨ea, runA, equal ▸ runB, ca, cb, ia, ib, by rw [evA]; rfl⟩

private theorem header_grants (test : HeaderTest) (s : Cpu) (rights : Authority) :
    DataGrants rights [test.check, test.branch] s := by
  cases test <;> simp [DataGrants, HeaderTest.check, HeaderTest.branch, HeaderTest.condition,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem profile_header_linked (fast : Bool) {base : Val} {rights : Authority} (test : HeaderTest) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 test.offset) (image : loaded (profileWrapperBytes fast) base s)
    (entry : CodeAuthority (profileWrapperBytes fast) base rights) (live : s.ms = none)
    (target : canonical (s.rip + 13#64 + test.displacement) = true) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rights s events (execute [test.check, test.branch] s) ∧
      HeaderRoute s (execute [test.check, test.branch] s) test ∧
      events = observations [test.check, test.branch] s := by
  have route := follow_header_test test s live target
  obtain ⟨events, run⟩ := wrapper_replay_image (profile_header_branch_checked fast test) pc image entry
    (header_grants test s rights) route.live
  exact ⟨events, profile_wrapper_linked run, route, replay_observes run⟩

private theorem header_observations (test : HeaderTest) (s : Cpu) (live : s.ms = none) :
    observations [test.check, test.branch] s =
      [(s.rip, test.check, []), (s.rip + 7#64, test.branch, [])] := by
  cases test <;> simp [observations, HeaderTest.check, HeaderTest.branch, HeaderTest.condition,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic, Flags.sub,
    Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, Oracle.draw]

theorem profile_paired_header_linked (fast : Bool) {base : Val} {rightsA rightsB : Authority} (test : HeaderTest) (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 test.offset) (pcB : b.rip = base + BitVec.ofNat 64 test.offset)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none) (sameHeader : a.regs.get .r12 = b.regs.get .r12)
    (targetA : canonical (a.rip + 13#64 + test.displacement) = true)
    (targetB : canonical (b.rip + 13#64 + test.displacement) = true) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute [test.check, test.branch] a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute [test.check, test.branch] b) ∧
      HeaderRoute a (execute [test.check, test.branch] a) test ∧
      HeaderRoute b (execute [test.check, test.branch] b) test ∧
      (execute [test.check, test.branch] a).rip = (execute [test.check, test.branch] b).rip ∧ events.length = 2 := by
  obtain ⟨ea, pathA, routeA, eventsA⟩ := profile_header_linked fast test a pcA imageA entryA aliveA targetA
  obtain ⟨eb, pathB, routeB, eventsB⟩ := profile_header_linked fast test b pcB imageB entryB aliveB targetB
  have samePc : a.rip = b.rip := pcA.trans pcB.symm
  have sameEvents : ea = eb := by
    rw [eventsA, eventsB, header_observations test a aliveA, header_observations test b aliveB, samePc]
  have sameNext : (execute [test.check, test.branch] a).rip = (execute [test.check, test.branch] b).rip := by
    rw [routeA.pc, routeB.pc, samePc, sameHeader]
  exact ⟨ea, pathA, sameEvents.symm ▸ pathB, routeA, routeB, sameNext, by rw [eventsA, header_observations test a aliveA]; rfl⟩

private theorem header_load_grants (s : Cpu) (rights : Authority)
    (readable : canonical (s.regs.get .rbx) = true ∧ rights.readable (s.regs.get .rbx)) :
    DataGrants rights [readHeader] s := by
  refine ⟨⟨[⟨false, s.regs.get .rbx, 1⟩], ?_, ?_⟩, trivial⟩
  · simp [readHeader, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]
  · intro access member p hit
    have eq : access = ⟨false, s.regs.get .rbx, 1⟩ := List.mem_singleton.mp member
    subst access
    obtain ⟨j, bound, rfl⟩ := hit
    have : j = 0 := by change j < 1 at bound; omega
    subst j
    simpa using readable

theorem profile_header_load_linked (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x17#64) (image : loaded (profileWrapperBytes fast) base s)
    (entry : CodeAuthority (profileWrapperBytes fast) base rights) (live : s.ms = none)
    (readable : canonical (s.regs.get .rbx) = true ∧ rights.readable (s.regs.get .rbx)) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rights s events (step readHeader s) ∧
      HeaderRead s (step readHeader s) ∧ events = observations [readHeader] s := by
  have result := read_header s live
  have active : (execute [readHeader] s).ms = none := result.live
  obtain ⟨events, run⟩ := wrapper_replay_image (profile_read_header_checked fast) pc image entry
    (header_load_grants s rights readable) active
  exact ⟨events, profile_wrapper_linked run, result, replay_observes run⟩

private theorem header_load_observations (s : Cpu) :
    observations [readHeader] s = [(s.rip, readHeader, [⟨false, s.regs.get .rbx, 1⟩])] := by
  simp [observations, readHeader, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]

theorem profile_paired_header_load (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x17#64) (pcB : b.rip = base + 0x17#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none) (sameInput : a.regs.get .rbx = b.regs.get .rbx)
    (sameByte : a.mem.readSize .b (a.regs.get .rbx) = b.mem.readSize .b (b.regs.get .rbx))
    (readA : canonical (a.regs.get .rbx) = true ∧ rightsA.readable (a.regs.get .rbx))
    (readB : canonical (b.regs.get .rbx) = true ∧ rightsB.readable (b.regs.get .rbx)) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (step readHeader a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (step readHeader b) ∧
      HeaderRead a (step readHeader a) ∧ HeaderRead b (step readHeader b) ∧
      (step readHeader a).regs.get .r12 = (step readHeader b).regs.get .r12 ∧ events.length = 1 := by
  obtain ⟨ea, pathA, resultA, seenA⟩ := profile_header_load_linked fast a pcA imageA entryA aliveA readA
  obtain ⟨eb, pathB, resultB, seenB⟩ := profile_header_load_linked fast b pcB imageB entryB aliveB readB
  have samePc : a.rip = b.rip := pcA.trans pcB.symm
  have sameEvents : ea = eb := by
    rw [seenA, seenB, header_load_observations a, header_load_observations b, samePc, sameInput]
  have sameHeader : (step readHeader a).regs.get .r12 = (step readHeader b).regs.get .r12 := by
    rw [resultA.header, resultB.header, sameByte]
  exact ⟨ea, pathA, sameEvents.symm ▸ pathB, resultA, resultB, sameHeader, by rw [seenA, header_load_observations]; rfl⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem profile_paired_load_and_compressed_test (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x17#64) (pcB : b.rip = base + 0x17#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none) (sameInput : a.regs.get .rbx = b.regs.get .rbx)
    (sameByte : a.mem.readSize .b (a.regs.get .rbx) = b.mem.readSize .b (b.regs.get .rbx))
    (readA : canonical (a.regs.get .rbx) = true ∧ rightsA.readable (a.regs.get .rbx))
    (readB : canonical (b.regs.get .rbx) = true ∧ rightsB.readable (b.regs.get .rbx))
    (target : canonical (base + 0x3ea#64) = true) :
    let t := HeaderTest.compressed
    let a' := step readHeader a
    let b' := step readHeader b
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute [t.check, t.branch] a') ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute [t.check, t.branch] b') ∧
      HeaderRead a a' ∧ HeaderRead b b' ∧ HeaderRoute a' (execute [t.check, t.branch] a') t ∧
      HeaderRoute b' (execute [t.check, t.branch] b') t ∧
      (execute [t.check, t.branch] a').rip = (execute [t.check, t.branch] b').rip := by
  let a' := step readHeader a
  let b' := step readHeader b
  obtain ⟨loadEvents, loadA, loadB, readOutA, readOutB, sameHeader, _⟩ :=
    profile_paired_header_load fast a b pcA pcB imageA imageB entryA entryB aliveA aliveB sameInput sameByte readA readB
  have nextA : a'.rip = base + BitVec.ofNat 64 HeaderTest.compressed.offset := by
    rw [readOutA.pc, pcA, BitVec.add_assoc]
    rfl
  have nextB : b'.rip = base + BitVec.ofNat 64 HeaderTest.compressed.offset := by
    rw [readOutB.pc, pcB, BitVec.add_assoc]
    rfl
  have loadedA : loaded (profileWrapperBytes fast) base a' := by
    intro i inside
    change UInt8.ofBitVec (a'.mem.read _) = _
    rw [readOutA.memory]
    exact imageA i inside
  have loadedB : loaded (profileWrapperBytes fast) base b' := by
    intro i inside
    change UInt8.ofBitVec (b'.mem.read _) = _
    rw [readOutB.memory]
    exact imageB i inside
  have targetA : canonical (a'.rip + 13#64 + HeaderTest.compressed.displacement) = true := by
    rw [nextA, HeaderTest.offset, HeaderTest.displacement, BitVec.add_assoc]
    simpa only [BitVec.add_assoc, show 27#64 + (13#64 + 962#64) = 1002#64 from by decide] using target
  have targetB : canonical (b'.rip + 13#64 + HeaderTest.compressed.displacement) = true := by
    rw [nextB, HeaderTest.offset, HeaderTest.displacement, BitVec.add_assoc]
    simpa only [BitVec.add_assoc, show 27#64 + (13#64 + 962#64) = 1002#64 from by decide] using target
  obtain ⟨branchEvents, branchA, branchB, routeA, routeB, sameNext, _⟩ :=
    profile_paired_header_linked fast HeaderTest.compressed a' b' nextA nextB loadedA loadedB entryA entryB
      readOutA.live readOutB.live sameHeader targetA targetB
  exact ⟨loadEvents ++ branchEvents, loadA.append branchA, loadB.append branchB,
    readOutA, readOutB, routeA, routeB, sameNext⟩

end Crypto.BlsG1Uncompress.X86_64
