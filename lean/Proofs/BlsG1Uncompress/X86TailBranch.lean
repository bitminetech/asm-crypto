import Proofs.BlsG1Uncompress.X86InfinityDispatch

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

def tailBranch : Instr := ⟨.jcc .ne 0x37a, 6⟩
def tailDecision : List Instr := [statusTest, tailBranch]

theorem tail_decision_checked : checkFragment 0x67 tailDecision = true := by decide +kernel

structure TailRouted (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if s.regs.get .rax = 0 then 9#64 else 9#64 + 0x37a#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem tail_route (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 9#64 + 0x37a#64) = true) :
    TailRouted s (execute tailDecision s) := by
  let mid := step statusTest s
  have facts : mid.rip = s.rip + 3#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.ne.eval mid.flags = !(s.regs.get .rax == 0#64) := by
    simp [mid, statusTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]
  obtain ⟨pos, regs, mem, alive, flag⟩ := facts
  have branchTarget : canonical (mid.rip + (6#64 + 0x37a#64)) = true := by
    have same : mid.rip + (6#64 + 0x37a#64) = s.rip + 9#64 + 0x37a#64 := by rw [pos]; bv_omega
    rw [same]; exact target
  have branchTarget' : canonical (mid.rip + 896#64) = true := by simpa using branchTarget
  change TailRouted s (step tailBranch mid)
  by_cases zero : s.regs.get .rax = 0#64
  · have transition : step tailBranch mid = {mid with rip := mid.rip + 6#64} := by
      simp [tailBranch, step, Cpu.stopped, alive, flag, zero, Cpu.setRipChecked, Cpu.setRip, Op.lockIllegal]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    simp [zero, pos, BitVec.add_assoc]
  · have transition : step tailBranch mid = {mid with rip := mid.rip + (6#64 + 0x37a#64)} := by
      simp [tailBranch, step, Cpu.stopped, alive, flag, zero, Cpu.setRipChecked, Cpu.setRip,
        Op.lockIllegal, branchTarget, branchTarget', BitVec.add_assoc]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    rw [pos]
    simp [zero, BitVec.add_assoc]

private theorem tail_grants (s : Cpu) (rights : Authority) : DataGrants rights tailDecision s := by
  simp [tailDecision, DataGrants, statusTest, tailBranch, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem tail_linked {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x67#64) (image : loaded x86Instructions base s)
    (entry : CodeAuthority x86Instructions base rights) (live : s.ms = none)
    (target : canonical (s.rip + 9#64 + 0x37a#64) = true) :
    ∃ events, LinkedReplay (wrapperFamily base) rights s events (execute tailDecision s) ∧
      TailRouted s (execute tailDecision s) ∧ events = observations tailDecision s := by
  have route := tail_route s live target
  obtain ⟨events, run⟩ := wrapper_replay tail_decision_checked pc image entry (tail_grants s rights) route.live
  exact ⟨events, replay_linked run, route, replay_observes run⟩

private theorem tail_observations (s : Cpu) (live : s.ms = none) :
    observations tailDecision s = [(s.rip, statusTest, []), (s.rip + 3#64, tailBranch, [])] := by
  simp [observations, tailDecision, statusTest, tailBranch, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.undefBit,
    Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]

theorem paired_tail_linked {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x67#64) (pcB : b.rip = base + 0x67#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none)
    (sameZero : (a.regs.get .rax = 0#64) ↔ (b.regs.get .rax = 0#64))
    (targetA : canonical (a.rip + 9#64 + 0x37a#64) = true)
    (targetB : canonical (b.rip + 9#64 + 0x37a#64) = true) :
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute tailDecision a) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute tailDecision b) ∧
      TailRouted a (execute tailDecision a) ∧ TailRouted b (execute tailDecision b) ∧
      (execute tailDecision a).rip = (execute tailDecision b).rip := by
  obtain ⟨ea, runA, routeA, seenA⟩ := tail_linked a pcA imageA entryA aliveA targetA
  obtain ⟨eb, runB, routeB, seenB⟩ := tail_linked b pcB imageB entryB aliveB targetB
  have samePc : a.rip = b.rip := pcA.trans pcB.symm
  have sameEvents : ea = eb := by
    rw [seenA, seenB, tail_observations a aliveA, tail_observations b aliveB, samePc]
  have sameNext : (execute tailDecision a).rip = (execute tailDecision b).rip := by
    rw [routeA.pc, routeB.pc, samePc]
    by_cases zero : a.regs.get .rax = 0#64
    · simp [zero, sameZero.mp zero]
    · have other : b.regs.get .rax ≠ 0#64 := mt sameZero.mpr zero
      simp [zero, other]
  exact ⟨ea, runA, sameEvents.symm ▸ runB, routeA, routeB, sameNext⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem paired_scan_and_tail {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x42#64) (pcB : b.rip = base + 0x42#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none) (sameInput : a.regs.get .rbx = b.regs.get .rbx)
    (inputA : ∀ j < 48, canonical (a.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsA.readable (a.regs.get .rbx + BitVec.ofNat 64 j))
    (inputB : ∀ j < 48, canonical (b.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsB.readable (b.regs.get .rbx + BitVec.ofNat 64 j))
    (sameTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rbx))) 1 =
      EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView b.mem) (b.regs.get .rbx))) 1)
    (invalidTarget : canonical (base + 0x3ea#64) = true) :
    let a' := execute tailScan a
    let b' := execute tailScan b
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute tailDecision a') ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute tailDecision b') ∧
      Scanned a a' ∧ Scanned b b' ∧ TailRouted a' (execute tailDecision a') ∧
      TailRouted b' (execute tailDecision b') ∧ (execute tailDecision a').rip = (execute tailDecision b').rip := by
  let a' := execute tailScan a
  let b' := execute tailScan b
  obtain ⟨scanEvents, scanA, scanB, resultA, resultB⟩ := paired_scan_linked a b pcA pcB imageA imageB
    entryA entryB aliveA aliveB sameInput inputA inputB
  have nextA : a'.rip = base + 0x67#64 := by rw [resultA.pc, pcA, BitVec.add_assoc]; rfl
  have nextB : b'.rip = base + 0x67#64 := by rw [resultB.pc, pcB, BitVec.add_assoc]; rfl
  have loadedA : loaded x86Instructions base a' := by
    intro i inside
    change UInt8.ofBitVec (a'.mem.read _) = _
    rw [resultA.memory]
    exact imageA i inside
  have loadedB : loaded x86Instructions base b' := by
    intro i inside
    change UInt8.ofBitVec (b'.mem.read _) = _
    rw [resultB.memory]
    exact imageB i inside
  have zeroSame : (a'.regs.get .rax = 0#64) ↔ (b'.regs.get .rax = 0#64) := by
    rw [scanned_infinity_bytes a aliveA, scanned_infinity_bytes b aliveB, sameTail]
  have targetA : canonical (a'.rip + 9#64 + 0x37a#64) = true := by
    rw [nextA]
    simpa only [BitVec.add_assoc, show 103#64 + (9#64 + 890#64) = 1002#64 from by decide] using invalidTarget
  have targetB : canonical (b'.rip + 9#64 + 0x37a#64) = true := by
    rw [nextB]
    simpa only [BitVec.add_assoc, show 103#64 + (9#64 + 890#64) = 1002#64 from by decide] using invalidTarget
  obtain ⟨tailEvents, tailA, tailB, routeA, routeB, sameNext⟩ :=
    paired_tail_linked a' b' nextA nextB loadedA loadedB entryA entryB resultA.live resultB.live zeroSame targetA targetB
  exact ⟨scanEvents ++ tailEvents, scanA.append tailA, scanB.append tailB, resultA, resultB, routeA, routeB, sameNext⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem paired_infinity_through_tail {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (cursor : InfinityCursor base rightsA rightsB 0x1b a b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (invalidTarget : canonical (base + 0x3ea#64) = true)
    (finiteTarget : canonical (base + 0x117#64) = true) :
    let x := HeaderTest.compressed
    let y := HeaderTest.infinity
    let z := HeaderTest.infinityHeader
    let a1 := execute [x.check, x.branch] a
    let b1 := execute [x.check, x.branch] b
    let a2 := execute [y.check, y.branch] a1
    let b2 := execute [y.check, y.branch] b1
    let a3 := execute [z.check, z.branch] a2
    let b3 := execute [z.check, z.branch] b2
    let a4 := execute tailScan a3
    let b4 := execute tailScan b3
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute tailDecision a4) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute tailDecision b4) ∧
      Scanned a3 a4 ∧ Scanned b3 b4 ∧ TailRouted a4 (execute tailDecision a4) ∧
      TailRouted b4 (execute tailDecision b4) ∧ (execute tailDecision a4).rip = (execute tailDecision b4).rip := by
  let x := HeaderTest.compressed
  let y := HeaderTest.infinity
  let z := HeaderTest.infinityHeader
  let a1 := execute [x.check, x.branch] a
  let b1 := execute [x.check, x.branch] b
  let a2 := execute [y.check, y.branch] a1
  let b2 := execute [y.check, y.branch] b1
  let a3 := execute [z.check, z.branch] a2
  let b3 := execute [z.check, z.branch] b2
  let a4 := execute tailScan a3
  let b4 := execute tailScan b3
  obtain ⟨prefixEvents, prefixA, prefixB, resultA, resultB, cur⟩ :=
    paired_infinity_header_and_scan a b cursor entryA entryB invalidTarget finiteTarget
  have nextA : a4.rip = base + 0x67#64 := by rw [resultA.pc, cur.pcA, BitVec.add_assoc]; rfl
  have nextB : b4.rip = base + 0x67#64 := by rw [resultB.pc, cur.pcB, BitVec.add_assoc]; rfl
  have loadedA : loaded x86Instructions base a4 := by
    intro i inside
    change UInt8.ofBitVec (a4.mem.read _) = _
    rw [resultA.memory]
    exact cur.imageA i inside
  have loadedB : loaded x86Instructions base b4 := by
    intro i inside
    change UInt8.ofBitVec (b4.mem.read _) = _
    rw [resultB.memory]
    exact cur.imageB i inside
  have zeroSame : (a4.regs.get .rax = 0#64) ↔ (b4.regs.get .rax = 0#64) := by
    rw [scanned_infinity_bytes a3 cur.aliveA, scanned_infinity_bytes b3 cur.aliveB, cur.sameTail]
  have targetA : canonical (a4.rip + 9#64 + 0x37a#64) = true := by
    rw [nextA]
    simpa only [BitVec.add_assoc, show 103#64 + (9#64 + 890#64) = 1002#64 from by decide] using invalidTarget
  have targetB : canonical (b4.rip + 9#64 + 0x37a#64) = true := by
    rw [nextB]
    simpa only [BitVec.add_assoc, show 103#64 + (9#64 + 890#64) = 1002#64 from by decide] using invalidTarget
  obtain ⟨tailEvents, tailA, tailB, routeA, routeB, sameNext⟩ := paired_tail_linked a4 b4 nextA nextB
    loadedA loadedB entryA entryB resultA.live resultB.live zeroSame targetA targetB
  exact ⟨prefixEvents ++ tailEvents, prefixA.append tailA, prefixB.append tailB,
    resultA, resultB, routeA, routeB, sameNext⟩

end Crypto.BlsG1Uncompress.X86_64
