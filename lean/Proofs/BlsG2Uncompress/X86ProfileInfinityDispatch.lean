import Proofs.BlsG2Uncompress.X86StatusReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_replay_image wrapper_observations_length)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

theorem infinity_jump_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + 0x3f6#64) = true) :
    step infinityJump s = {s with rip := s.rip + 5#64 + 0x3f6#64} := by
  have target' : canonical (s.rip + 1019#64) = true := by simpa [BitVec.add_assoc] using target
  simp [infinityJump, step, Cpu.stopped, live, Cpu.setRipChecked, target', BitVec.add_assoc]

private theorem jump_grants (rights : Authority) (s : Cpu) : DataGrants rights [infinityJump] s := by
  simp [DataGrants, infinityJump, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem profile_paired_infinity_jump (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x1b1#64) (pcB : b.rip = base + 0x1b1#64)
    (imageA : loaded (instructions fast) base a) (imageB : loaded (instructions fast) base b)
    (entryA : CodeAuthority (instructions fast) base rightsA) (entryB : CodeAuthority (instructions fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none) (target : canonical (base + 0x5ac#64) = true) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (step infinityJump a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (step infinityJump b) ∧
      (step infinityJump a).rip = base + 0x5ac#64 ∧ (step infinityJump b).rip = base + 0x5ac#64 ∧ events.length = 1 := by
  have destA : canonical (a.rip + 5#64 + 0x3f6#64) = true := by
    rw [pcA]; simpa only [BitVec.add_assoc, show 0x1b1#64 + (5#64 + 0x3f6#64) = 0x5ac#64 from by decide] using target
  have destB : canonical (b.rip + 5#64 + 0x3f6#64) = true := by
    rw [pcB]; simpa only [BitVec.add_assoc, show 0x1b1#64 + (5#64 + 0x3f6#64) = 0x5ac#64 from by decide] using target
  have effectA := infinity_jump_effect a liveA destA
  have effectB := infinity_jump_effect b liveB destB
  have aliveA : (execute [infinityJump] a).ms = none := by change (step infinityJump a).ms = none; rw [effectA]; exact liveA
  have aliveB : (execute [infinityJump] b).ms = none := by change (step infinityJump b).ms = none; rw [effectB]; exact liveB
  obtain ⟨ea, runA⟩ := wrapper_replay_image (infinity_jump_checked fast) pcA imageA entryA (jump_grants rightsA a) aliveA
  obtain ⟨eb, runB⟩ := wrapper_replay_image (infinity_jump_checked fast) pcB imageB entryB (jump_grants rightsB b) aliveB
  have same : ea = eb := by
    rw [replay_observes runA, replay_observes runB]
    simp [observations, infinityJump, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, pcA, pcB]
  have nextA : (step infinityJump a).rip = base + 0x5ac#64 := by rw [effectA, pcA]; simp [BitVec.add_assoc]
  have nextB : (step infinityJump b).rip = base + 0x5ac#64 := by rw [effectB, pcB]; simp [BitVec.add_assoc]
  exact ⟨ea, profile_wrapper_linked runA, same ▸ profile_wrapper_linked runB, nextA, nextB, by rw [replay_observes runA, wrapper_observations_length]; rfl⟩

structure ProfileInfinityCursor (fast : Bool) (base : Val) (rightsA rightsB : Authority) (offset : Nat) (a b : Cpu) : Prop where
  pcA : a.rip = base + BitVec.ofNat 64 offset
  pcB : b.rip = base + BitVec.ofNat 64 offset
  imageA : loaded (instructions fast) base a
  imageB : loaded (instructions fast) base b
  aliveA : a.ms = none
  aliveB : b.ms = none
  headerA : a.regs.get .r12 = 192#64
  headerB : b.regs.get .r12 = 192#64
  inputSame : a.regs.get .rbx = b.regs.get .rbx
  sameTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
    (Crypto.BlsG2Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rbx))) 1 =
    EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
    (Crypto.BlsG2Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView b.mem) (b.regs.get .rbx))) 1
  inputA : ∀ j < 96, canonical (a.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
    rightsA.readable (a.regs.get .rbx + BitVec.ofNat 64 j)
  inputB : ∀ j < 96, canonical (b.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
    rightsB.readable (b.regs.get .rbx + BitVec.ofNat 64 j)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem profile_paired_infinity_test (fast : Bool) {base : Val} {rightsA rightsB : Authority}
    (test : HeaderTest) (a b : Cpu) (cursor : ProfileInfinityCursor fast base rightsA rightsB test.offset a b)
    (entryA : CodeAuthority (instructions fast) base rightsA) (entryB : CodeAuthority (instructions fast) base rightsB)
    (target : canonical (base + BitVec.ofNat 64 (test.offset + 13) + test.displacement) = true) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute [test.check, test.branch] a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute [test.check, test.branch] b) ∧
      ProfileInfinityCursor fast base rightsA rightsB (test.offset + 13)
        (execute [test.check, test.branch] a) (execute [test.check, test.branch] b) ∧
      events.length = 2 ∧ HeaderRoute a (execute [test.check, test.branch] a) test ∧
      HeaderRoute b (execute [test.check, test.branch] b) test := by
  have targetA : canonical (a.rip + 13#64 + test.displacement) = true := by
    rw [cursor.pcA]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using target
  have targetB : canonical (b.rip + 13#64 + test.displacement) = true := by
    rw [cursor.pcB]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using target
  have headers : a.regs.get .r12 = b.regs.get .r12 := cursor.headerA.trans cursor.headerB.symm
  obtain ⟨events, pathA, pathB, routeA, routeB, _, count⟩ := profile_paired_header_linked fast test a b cursor.pcA cursor.pcB
    cursor.imageA cursor.imageB entryA entryB cursor.aliveA cursor.aliveB headers targetA targetB
  have falls : test.taken 192#64 = false := by cases test <;> decide +kernel
  refine ⟨events, pathA, pathB, ⟨?_, ?_, ?_, ?_, routeA.live, routeB.live, ?_, ?_, ?_, ?_, ?_, ?_⟩, count, routeA, routeB⟩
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
    (entryA : CodeAuthority (instructions fast) base rightsA) (entryB : CodeAuthority (instructions fast) base rightsB)
    (invalidTarget : canonical (base + 0x5c3#64) = true)
    (finiteTarget : canonical (base + 0x1b6#64) = true) :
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
      ProfileInfinityCursor fast base rightsA rightsB 0x42 a3 b3 ∧
      events.length = 22 ∧ a3.regs = a.regs ∧ b3.regs = b.regs ∧ a3.mem = a.mem ∧ b3.mem = b.mem := by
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
    change canonical (base + 40#64 + 1435#64) = true
    simpa only [BitVec.add_assoc, show 40#64 + 1435#64 = 1475#64 from by decide] using invalidTarget
  have targetY : canonical (base + BitVec.ofNat 64 (y.offset + 13) + y.displacement) = true := by
    change canonical (base + 53#64 + 385#64) = true
    simpa only [BitVec.add_assoc, show 53#64 + 385#64 = 438#64 from by decide] using finiteTarget
  have targetZ : canonical (base + BitVec.ofNat 64 (z.offset + 13) + z.displacement) = true := by
    change canonical (base + 66#64 + 1409#64) = true
    simpa only [BitVec.add_assoc, show 66#64 + 1409#64 = 1475#64 from by decide] using invalidTarget
  obtain ⟨ex, ax, bx, cx, nx, lx, rx⟩ := profile_paired_infinity_test fast x a b cursor entryA entryB targetX
  obtain ⟨ey, ay, by', cy, ny, ly, ry⟩ := profile_paired_infinity_test fast y a1 b1 cx entryA entryB targetY
  obtain ⟨ez, az, bz, cz, nz, lz, rz⟩ := profile_paired_infinity_test fast z a2 b2 cy entryA entryB targetZ
  obtain ⟨scan, ascan, bscan, resultA, resultB, ns⟩ := profile_paired_scan_linked fast a3 b3 cz.pcA cz.pcB
    cz.imageA cz.imageB entryA entryB cz.aliveA cz.aliveB cz.inputSame cz.inputA cz.inputB
  exact ⟨ex ++ ey ++ ez ++ scan, ((ax.append ay).append az).append ascan,
    ((bx.append by').append bz).append bscan, resultA, resultB, cz,
    (by simp only [List.length_append, nx, ny, nz, ns]; rfl),
    lz.registers.trans (ly.registers.trans lx.registers), rz.registers.trans (ry.registers.trans rx.registers),
    lz.memory.trans (ly.memory.trans lx.memory), rz.memory.trans (ry.memory.trans rx.memory)⟩

#print axioms infinity_jump_effect
#print axioms profile_paired_infinity_jump
#print axioms profile_paired_infinity_test
#print axioms profile_paired_infinity_header_and_scan

end Crypto.BlsG2Uncompress.X86_64
