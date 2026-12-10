import Proofs.BlsG1Uncompress.X86HeaderReplay
import Proofs.BlsG1Uncompress.X86ScanReplay

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

structure InfinityCursor (base : Val) (rightsA rightsB : Authority) (offset : Nat) (a b : Cpu) : Prop where
  pcA : a.rip = base + BitVec.ofNat 64 offset
  pcB : b.rip = base + BitVec.ofNat 64 offset
  imageA : loaded x86Instructions base a
  imageB : loaded x86Instructions base b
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
theorem paired_infinity_test {base : Val} {rightsA rightsB : Authority}
    (test : HeaderTest) (a b : Cpu) (cursor : InfinityCursor base rightsA rightsB test.offset a b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (target : canonical (base + BitVec.ofNat 64 (test.offset + 13) + test.displacement) = true) :
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute [test.check, test.branch] a) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute [test.check, test.branch] b) ∧
      InfinityCursor base rightsA rightsB (test.offset + 13)
        (execute [test.check, test.branch] a) (execute [test.check, test.branch] b) := by
  have targetA : canonical (a.rip + 13#64 + test.displacement) = true := by
    rw [cursor.pcA]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using target
  have targetB : canonical (b.rip + 13#64 + test.displacement) = true := by
    rw [cursor.pcB]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using target
  have headers : a.regs.get .r12 = b.regs.get .r12 := cursor.headerA.trans cursor.headerB.symm
  obtain ⟨events, pathA, pathB, routeA, routeB, _⟩ := paired_header_linked test a b cursor.pcA cursor.pcB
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
theorem paired_infinity_header_and_scan {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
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
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute tailScan a3) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute tailScan b3) ∧
      Scanned a3 (execute tailScan a3) ∧ Scanned b3 (execute tailScan b3) ∧
      InfinityCursor base rightsA rightsB 0x42 a3 b3 := by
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
  obtain ⟨ex, ax, bx, cx⟩ := paired_infinity_test x a b cursor entryA entryB targetX
  obtain ⟨ey, ay, by', cy⟩ := paired_infinity_test y a1 b1 cx entryA entryB targetY
  obtain ⟨ez, az, bz, cz⟩ := paired_infinity_test z a2 b2 cy entryA entryB targetZ
  obtain ⟨scan, ascan, bscan, resultA, resultB⟩ := paired_scan_linked a3 b3 cz.pcA cz.pcB
    cz.imageA cz.imageB entryA entryB cz.aliveA cz.aliveB cz.inputSame cz.inputA cz.inputB
  exact ⟨ex ++ ey ++ ez ++ scan, ((ax.append ay).append az).append ascan,
    ((bx.append by').append bz).append bscan, resultA, resultB, cz⟩

end Crypto.BlsG1Uncompress.X86_64
