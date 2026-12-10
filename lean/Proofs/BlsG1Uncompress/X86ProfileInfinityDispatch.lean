import Proofs.BlsG1Uncompress.X86ProfileHeader
import Proofs.BlsG1Uncompress.X86TailBranch
import Proofs.BlsG1Uncompress.X86InfinityJump
import Proofs.BlsG1Uncompress.X86ProfileReturn

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

theorem profile_tail_decision_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0x67 tailDecision = true := by
  cases fast <;> decide +kernel

theorem profile_infinity_jump_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0x112 [infinityJump] = true := by
  cases fast <;> decide +kernel

private theorem tail_grants (s : Cpu) (rights : Authority) : DataGrants rights tailDecision s := by
  simp [tailDecision, DataGrants, statusTest, tailBranch, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem profile_tail_linked (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x67#64) (image : loaded (profileWrapperBytes fast) base s)
    (entry : CodeAuthority (profileWrapperBytes fast) base rights) (live : s.ms = none)
    (target : canonical (s.rip + 9#64 + 0x37a#64) = true) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rights s events (execute tailDecision s) ∧
      TailRouted s (execute tailDecision s) ∧ events = observations tailDecision s := by
  have route := tail_route s live target
  obtain ⟨events, run⟩ := wrapper_replay_image (profile_tail_decision_checked fast) pc image entry (tail_grants s rights) route.live
  exact ⟨events, profile_wrapper_linked run, route, replay_observes run⟩

private theorem tail_observations (s : Cpu) (live : s.ms = none) :
    observations tailDecision s = [(s.rip, statusTest, []), (s.rip + 3#64, tailBranch, [])] := by
  simp [observations, tailDecision, statusTest, tailBranch, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.undefBit,
    Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]

theorem profile_paired_tail_linked (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x67#64) (pcB : b.rip = base + 0x67#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none)
    (sameZero : (a.regs.get .rax = 0#64) ↔ (b.regs.get .rax = 0#64))
    (targetA : canonical (a.rip + 9#64 + 0x37a#64) = true)
    (targetB : canonical (b.rip + 9#64 + 0x37a#64) = true) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute tailDecision a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute tailDecision b) ∧
      TailRouted a (execute tailDecision a) ∧ TailRouted b (execute tailDecision b) ∧
      (execute tailDecision a).rip = (execute tailDecision b).rip ∧ events.length = 2 := by
  obtain ⟨ea, runA, routeA, seenA⟩ := profile_tail_linked fast a pcA imageA entryA aliveA targetA
  obtain ⟨eb, runB, routeB, seenB⟩ := profile_tail_linked fast b pcB imageB entryB aliveB targetB
  have samePc : a.rip = b.rip := pcA.trans pcB.symm
  have sameEvents : ea = eb := by
    rw [seenA, seenB, tail_observations a aliveA, tail_observations b aliveB, samePc]
  have sameNext : (execute tailDecision a).rip = (execute tailDecision b).rip := by
    rw [routeA.pc, routeB.pc, samePc]
    by_cases zero : a.regs.get .rax = 0#64
    · simp [zero, sameZero.mp zero]
    · have other : b.regs.get .rax ≠ 0#64 := mt sameZero.mpr zero
      simp [zero, other]
  exact ⟨ea, runA, sameEvents.symm ▸ runB, routeA, routeB, sameNext, by rw [seenA, wrapper_observations_length]; rfl⟩

private theorem jump_grants (rights : Authority) (s : Cpu) : DataGrants rights [infinityJump] s := by
  simp [DataGrants, infinityJump, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem profile_paired_infinity_jump (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x112#64) (pcB : b.rip = base + 0x112#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none) (target : canonical (base + 0x3d3#64) = true) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (step infinityJump a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (step infinityJump b) ∧
      (step infinityJump a).rip = base + 0x3d3#64 ∧ (step infinityJump b).rip = base + 0x3d3#64 ∧ events.length = 1 := by
  have destA : canonical (a.rip + 5#64 + 0x2bc#64) = true := by
    rw [pcA]; simpa only [BitVec.add_assoc, show 0x112#64 + (5#64 + 0x2bc#64) = 0x3d3#64 from by decide] using target
  have destB : canonical (b.rip + 5#64 + 0x2bc#64) = true := by
    rw [pcB]; simpa only [BitVec.add_assoc, show 0x112#64 + (5#64 + 0x2bc#64) = 0x3d3#64 from by decide] using target
  have effectA := infinity_jump_effect a liveA destA
  have effectB := infinity_jump_effect b liveB destB
  have aliveA : (execute [infinityJump] a).ms = none := by change (step infinityJump a).ms = none; rw [effectA]; exact liveA
  have aliveB : (execute [infinityJump] b).ms = none := by change (step infinityJump b).ms = none; rw [effectB]; exact liveB
  obtain ⟨ea, runA⟩ := wrapper_replay_image (profile_infinity_jump_checked fast) pcA imageA entryA (jump_grants rightsA a) aliveA
  obtain ⟨eb, runB⟩ := wrapper_replay_image (profile_infinity_jump_checked fast) pcB imageB entryB (jump_grants rightsB b) aliveB
  have same : ea = eb := by
    rw [replay_observes runA, replay_observes runB]
    simp [observations, infinityJump, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, pcA, pcB]
  have nextA : (step infinityJump a).rip = base + 0x3d3#64 := by rw [effectA, pcA]; simp [BitVec.add_assoc]
  have nextB : (step infinityJump b).rip = base + 0x3d3#64 := by rw [effectB, pcB]; simp [BitVec.add_assoc]
  exact ⟨ea, profile_wrapper_linked runA, same ▸ profile_wrapper_linked runB, nextA, nextB, by rw [replay_observes runA, wrapper_observations_length]; rfl⟩

structure ProfileInfinityCursor (fast : Bool) (base : Val) (rightsA rightsB : Authority) (offset : Nat) (a b : Cpu) : Prop where
  pcA : a.rip = base + BitVec.ofNat 64 offset
  pcB : b.rip = base + BitVec.ofNat 64 offset
  imageA : loaded (profileWrapperBytes fast) base a
  imageB : loaded (profileWrapperBytes fast) base b
  aliveA : a.ms = none
  aliveB : b.ms = none
  headerA : a.regs.get .r12 = 192#64
  headerB : b.regs.get .r12 = 192#64
  inputSame : a.regs.get .rbx = b.regs.get .rbx
  sameTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
    (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rbx))) 1 =
    EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
    (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView b.mem) (b.regs.get .rbx))) 1
  inputA : ∀ j < 48, canonical (a.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
    rightsA.readable (a.regs.get .rbx + BitVec.ofNat 64 j)
  inputB : ∀ j < 48, canonical (b.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
    rightsB.readable (b.regs.get .rbx + BitVec.ofNat 64 j)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem profile_paired_infinity_test (fast : Bool) {base : Val} {rightsA rightsB : Authority}
    (test : HeaderTest) (a b : Cpu) (cursor : ProfileInfinityCursor fast base rightsA rightsB test.offset a b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (target : canonical (base + BitVec.ofNat 64 (test.offset + 13) + test.displacement) = true) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute [test.check, test.branch] a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute [test.check, test.branch] b) ∧
      ProfileInfinityCursor fast base rightsA rightsB (test.offset + 13)
        (execute [test.check, test.branch] a) (execute [test.check, test.branch] b) := by
  have targetA : canonical (a.rip + 13#64 + test.displacement) = true := by
    rw [cursor.pcA]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using target
  have targetB : canonical (b.rip + 13#64 + test.displacement) = true := by
    rw [cursor.pcB]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using target
  have headers : a.regs.get .r12 = b.regs.get .r12 := cursor.headerA.trans cursor.headerB.symm
  obtain ⟨events, pathA, pathB, routeA, routeB, _, _⟩ := profile_paired_header_linked fast test a b cursor.pcA cursor.pcB
    cursor.imageA cursor.imageB entryA entryB cursor.aliveA cursor.aliveB headers targetA targetB
  have falls : test.taken 192#64 = false := by cases test <;> decide +kernel
  refine ⟨events, pathA, pathB, ⟨?_, ?_, ?_, ?_, routeA.live, routeB.live, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [routeA.pc, cursor.headerA, falls, Bool.false_eq_true, if_false, cursor.pcA,
      BitVec.ofNat_add, BitVec.add_assoc]
  · simp only [routeB.pc, cursor.headerB, falls, Bool.false_eq_true, if_false, cursor.pcB,
      BitVec.ofNat_add, BitVec.add_assoc]
  · intro j inside
    change UInt8.ofBitVec ((execute [test.check, test.branch] a).mem.read _) = _
    rw [routeA.memory]
    exact cursor.imageA j inside
  · intro j inside
    change UInt8.ofBitVec ((execute [test.check, test.branch] b).mem.read _) = _
    rw [routeB.memory]
    exact cursor.imageB j inside
  · rw [routeA.registers]; exact cursor.headerA
  · rw [routeB.registers]; exact cursor.headerB
  · rw [routeA.registers, routeB.registers]; exact cursor.inputSame
  · rw [routeA.memory, routeB.memory, routeA.registers, routeB.registers]
    exact cursor.sameTail
  · intro j inside
    rw [routeA.registers]
    exact cursor.inputA j inside
  · intro j inside
    rw [routeB.registers]
    exact cursor.inputB j inside

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem profile_paired_infinity_header_and_scan (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (cursor : ProfileInfinityCursor fast base rightsA rightsB 0x1b a b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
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
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute tailScan a3) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute tailScan b3) ∧
      Scanned a3 (execute tailScan a3) ∧ Scanned b3 (execute tailScan b3) ∧
      ProfileInfinityCursor fast base rightsA rightsB 0x42 a3 b3 := by
  let x := HeaderTest.compressed
  let y := HeaderTest.infinity
  let z := HeaderTest.infinityHeader
  let a1 := execute [x.check, x.branch] a
  let b1 := execute [x.check, x.branch] b
  let a2 := execute [y.check, y.branch] a1
  let b2 := execute [y.check, y.branch] b1
  let a3 := execute [z.check, z.branch] a2
  let b3 := execute [z.check, z.branch] b2
  have targetX : canonical (base + BitVec.ofNat 64 (x.offset + 13) + x.displacement) = true := by
    change canonical (base + 40#64 + 962#64) = true
    simpa only [BitVec.add_assoc, show 40#64 + 962#64 = 1002#64 from by decide] using invalidTarget
  have targetY : canonical (base + BitVec.ofNat 64 (y.offset + 13) + y.displacement) = true := by
    change canonical (base + 53#64 + 226#64) = true
    simpa only [BitVec.add_assoc, show 53#64 + 226#64 = 279#64 from by decide] using finiteTarget
  have targetZ : canonical (base + BitVec.ofNat 64 (z.offset + 13) + z.displacement) = true := by
    change canonical (base + 66#64 + 936#64) = true
    simpa only [BitVec.add_assoc, show 66#64 + 936#64 = 1002#64 from by decide] using invalidTarget
  obtain ⟨ex, ax, bx, cx⟩ := profile_paired_infinity_test fast x a b cursor entryA entryB targetX
  obtain ⟨ey, ay, by', cy⟩ := profile_paired_infinity_test fast y a1 b1 cx entryA entryB targetY
  obtain ⟨ez, az, bz, cz⟩ := profile_paired_infinity_test fast z a2 b2 cy entryA entryB targetZ
  obtain ⟨scan, ascan, bscan, resultA, resultB, _⟩ := profile_paired_scan_linked fast a3 b3 cz.pcA cz.pcB
    cz.imageA cz.imageB entryA entryB cz.aliveA cz.aliveB cz.inputSame cz.inputA cz.inputB
  exact ⟨ex ++ ey ++ ez ++ scan, ((ax.append ay).append az).append ascan,
    ((bx.append by').append bz).append bscan, resultA, resultB, cz⟩

end Crypto.BlsG1Uncompress.X86_64
