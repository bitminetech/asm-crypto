import Proofs.BlsG1Uncompress.X86TailBranch
import Proofs.BlsG1Uncompress.X86HeaderLoadReplay
import Proofs.BlsG1Uncompress.X86ReturnReplay

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem paired_invalid_tail_return {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x67#64) (pcB : b.rip = base + 0x67#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none)
    (badA : a.regs.get .rax ≠ 0#64) (badB : b.regs.get .rax ≠ 0#64)
    (targetA : canonical (a.rip + 9#64 + 0x37a#64) = true)
    (targetB : canonical (b.rip + 9#64 + 0x37a#64) = true)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (returnA : canonical (a.mem.readSize .q (a.regs.get .rsp + 216#64 + 48#64)) = true)
    (returnB : canonical (b.mem.readSize .q (b.regs.get .rsp + 216#64 + 48#64)) = true)
    (readA : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, a.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsA.readable p)
    (readB : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, b.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsB.readable p) :
    let a' := execute tailDecision a
    let b' := execute tailDecision b
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute (ReturnLane false) a') ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute (ReturnLane false) b') ∧
      (execute (ReturnLane false) a').regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) b').regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) a').mem = a.mem ∧ (execute (ReturnLane false) b').mem = b.mem := by
  let a' := execute tailDecision a
  let b' := execute tailDecision b
  obtain ⟨prefixEvents, runA, runB, ra, rb, _⟩ := paired_tail_linked a b pcA pcB imageA imageB entryA entryB
    aliveA aliveB (by simp [badA, badB]) targetA targetB
  have nextA : a'.rip = base + BitVec.ofNat 64 (returnOffset false) := by
    rw [ra.pc, pcA]; simp [badA, returnOffset, BitVec.add_assoc]
  have nextB : b'.rip = base + BitVec.ofNat 64 (returnOffset false) := by
    rw [rb.pc, pcB]; simp [badB, returnOffset, BitVec.add_assoc]
  have loadedA : loaded x86Instructions base a' := by
    intro i hi
    change UInt8.ofBitVec (a'.mem.read _) = _
    rw [ra.memory]
    exact imageA i hi
  have loadedB : loaded x86Instructions base b' := by
    intro i hi
    change UInt8.ofBitVec (b'.mem.read _) = _
    rw [rb.memory]
    exact imageB i hi
  have stack : a'.regs.get .rsp = b'.regs.get .rsp := by rw [ra.registers, rb.registers, sameStack]
  have retA : canonical (a'.mem.readSize .q (a'.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [ra.memory, ra.registers]; exact returnA
  have retB : canonical (b'.mem.readSize .q (b'.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [rb.memory, rb.registers]; exact returnB
  have grantA : DataGrants rightsA (ReturnLane false) a' := by
    apply return_grants rightsA false a' ra.live
    rw [ra.registers]; exact readA
  have grantB : DataGrants rightsB (ReturnLane false) b' := by
    apply return_grants rightsB false b' rb.live
    rw [rb.registers]; exact readB
  obtain ⟨suffixEvents, endA, endB⟩ := paired_return_linked false a' b' nextA nextB loadedA loadedB
    entryA entryB ra.live rb.live retA retB stack grantA grantB
  exact ⟨prefixEvents ++ suffixEvents, runA.append endA, runB.append endB,
    (return_effect false a' ra.live retA).1, (return_effect false b' rb.live retB).1,
    (return_effect false a' ra.live retA).2.2.2.1.trans ra.memory,
    (return_effect false b' rb.live retB).2.2.2.1.trans rb.memory⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem paired_invalid_scan_return {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x42#64) (pcB : b.rip = base + 0x42#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none)
    (sameInput : a.regs.get .rbx = b.regs.get .rbx)
    (inputA : ∀ j < 48, canonical (a.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsA.readable (a.regs.get .rbx + BitVec.ofNat 64 j))
    (inputB : ∀ j < 48, canonical (b.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsB.readable (b.regs.get .rbx + BitVec.ofNat 64 j))
    (badTailA : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rbx))) 1 ≠ true)
    (sameTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rbx))) 1 =
      EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView b.mem) (b.regs.get .rbx))) 1)
    (invalidTarget : canonical (base + 0x3ea#64) = true)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (returnA : canonical (a.mem.readSize .q (a.regs.get .rsp + 216#64 + 48#64)) = true)
    (returnB : canonical (b.mem.readSize .q (b.regs.get .rsp + 216#64 + 48#64)) = true)
    (readA : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, a.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsA.readable p)
    (readB : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, b.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsB.readable p) :
    let a' := execute tailScan a
    let b' := execute tailScan b
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events
      (execute (ReturnLane false) (execute tailDecision a')) ∧
      LinkedReplay (wrapperFamily base) rightsB b events
      (execute (ReturnLane false) (execute tailDecision b')) ∧
      (execute (ReturnLane false) (execute tailDecision a')).regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) (execute tailDecision b')).regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) (execute tailDecision a')).mem = a.mem ∧
      (execute (ReturnLane false) (execute tailDecision b')).mem = b.mem := by
  let a' := execute tailScan a
  let b' := execute tailScan b
  obtain ⟨scanEvents, scanA, scanB, sa, sb⟩ := paired_scan_linked a b pcA pcB imageA imageB
    entryA entryB aliveA aliveB sameInput inputA inputB
  have nextA : a'.rip = base + 0x67#64 := by rw [sa.pc, pcA, BitVec.add_assoc]; rfl
  have nextB : b'.rip = base + 0x67#64 := by rw [sb.pc, pcB, BitVec.add_assoc]; rfl
  have loadedA : loaded x86Instructions base a' := by
    intro i hi
    change UInt8.ofBitVec (a'.mem.read _) = _
    rw [sa.memory]
    exact imageA i hi
  have loadedB : loaded x86Instructions base b' := by
    intro i hi
    change UInt8.ofBitVec (b'.mem.read _) = _
    rw [sb.memory]
    exact imageB i hi
  have badA : a'.regs.get .rax ≠ 0#64 := mt (scanned_infinity_bytes a aliveA).mp badTailA
  have badB : b'.regs.get .rax ≠ 0#64 := by
    apply mt (scanned_infinity_bytes b aliveB).mp
    rw [← sameTail]
    exact badTailA
  have targetA : canonical (a'.rip + 9#64 + 0x37a#64) = true := by
    rw [nextA]
    simpa only [BitVec.add_assoc, show 103#64 + (9#64 + 890#64) = 1002#64 from by decide] using invalidTarget
  have targetB : canonical (b'.rip + 9#64 + 0x37a#64) = true := by
    rw [nextB]
    simpa only [BitVec.add_assoc, show 103#64 + (9#64 + 890#64) = 1002#64 from by decide] using invalidTarget
  have stack : a'.regs.get .rsp = b'.regs.get .rsp := by rw [sa.stack, sb.stack, sameStack]
  have retA : canonical (a'.mem.readSize .q (a'.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [sa.memory, sa.stack]; exact returnA
  have retB : canonical (b'.mem.readSize .q (b'.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [sb.memory, sb.stack]; exact returnB
  have readableA : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, a'.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsA.readable p := by rw [sa.stack]; exact readA
  have readableB : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, b'.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsB.readable p := by rw [sb.stack]; exact readB
  obtain ⟨endEvents, endA, endB, statusA, statusB, memA, memB⟩ := paired_invalid_tail_return a' b' nextA nextB loadedA loadedB
    entryA entryB sa.live sb.live badA badB targetA targetB stack retA retB readableA readableB
  exact ⟨scanEvents ++ endEvents, scanA.append endA, scanB.append endB, statusA, statusB, memA.trans sa.memory, memB.trans sb.memory⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem paired_invalid_header_return {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (cursor : InfinityCursor base rightsA rightsB 0x1b a b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (badTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rbx))) 1 ≠ true)
    (invalidTarget : canonical (base + 0x3ea#64) = true)
    (finiteTarget : canonical (base + 0x117#64) = true)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (returnA : canonical (a.mem.readSize .q (a.regs.get .rsp + 216#64 + 48#64)) = true)
    (returnB : canonical (b.mem.readSize .q (b.regs.get .rsp + 216#64 + 48#64)) = true)
    (readA : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, a.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsA.readable p)
    (readB : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, b.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsB.readable p) :
    let x := HeaderTest.compressed
    let y := HeaderTest.infinity
    let z := HeaderTest.infinityHeader
    let a1 := execute [x.check, x.branch] a
    let b1 := execute [x.check, x.branch] b
    let a2 := execute [y.check, y.branch] a1
    let b2 := execute [y.check, y.branch] b1
    let a3 := execute [z.check, z.branch] a2
    let b3 := execute [z.check, z.branch] b2
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events
      (execute (ReturnLane false) (execute tailDecision (execute tailScan a3))) ∧
      LinkedReplay (wrapperFamily base) rightsB b events
      (execute (ReturnLane false) (execute tailDecision (execute tailScan b3))) ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan a3))).regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan b3))).regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan a3))).mem = a.mem ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan b3))).mem = b.mem := by
  let x := HeaderTest.compressed
  let y := HeaderTest.infinity
  let z := HeaderTest.infinityHeader
  let a1 := execute [x.check, x.branch] a
  let b1 := execute [x.check, x.branch] b
  let a2 := execute [y.check, y.branch] a1
  let b2 := execute [y.check, y.branch] b1
  let a3 := execute [z.check, z.branch] a2
  let b3 := execute [z.check, z.branch] b2
  have tx : canonical (base + BitVec.ofNat 64 (x.offset + 13) + x.displacement) = true := by
    change canonical (base + 40#64 + 962#64) = true
    simpa only [BitVec.add_assoc, show 40#64 + 962#64 = 1002#64 from by decide] using invalidTarget
  have ty : canonical (base + BitVec.ofNat 64 (y.offset + 13) + y.displacement) = true := by
    change canonical (base + 53#64 + 226#64) = true
    simpa only [BitVec.add_assoc, show 53#64 + 226#64 = 279#64 from by decide] using finiteTarget
  have tz : canonical (base + BitVec.ofNat 64 (z.offset + 13) + z.displacement) = true := by
    change canonical (base + 66#64 + 936#64) = true
    simpa only [BitVec.add_assoc, show 66#64 + 936#64 = 1002#64 from by decide] using invalidTarget
  obtain ⟨ex, ax, bx, cx⟩ := paired_infinity_test x a b cursor entryA entryB tx
  obtain ⟨ey, ay, by', cy⟩ := paired_infinity_test y a1 b1 cx entryA entryB ty
  obtain ⟨ez, az, bz, cz⟩ := paired_infinity_test z a2 b2 cy entryA entryB tz
  have route (test : HeaderTest) (u : Cpu) (pc : u.rip = base + BitVec.ofNat 64 test.offset)
      (live : u.ms = none) (target : canonical (base + BitVec.ofNat 64 (test.offset + 13) + test.displacement) = true) :
      HeaderRoute u (execute [test.check, test.branch] u) test := by
    apply follow_header_test test u live
    rw [pc]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using target
  have rax := route x a cursor.pcA cursor.aliveA tx
  have rbx := route x b cursor.pcB cursor.aliveB tx
  have ray := route y a1 cx.pcA cx.aliveA ty
  have rby := route y b1 cx.pcB cx.aliveB ty
  have raz := route z a2 cy.pcA cy.aliveA tz
  have rbz := route z b2 cy.pcB cy.aliveB tz
  have regsA : a3.regs = a.regs := raz.registers.trans (ray.registers.trans rax.registers)
  have regsB : b3.regs = b.regs := rbz.registers.trans (rby.registers.trans rbx.registers)
  have memA : a3.mem = a.mem := raz.memory.trans (ray.memory.trans rax.memory)
  have memB : b3.mem = b.mem := rbz.memory.trans (rby.memory.trans rbx.memory)
  have bad : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a3.mem) (a3.regs.get .rbx))) 1 ≠ true := by
    rw [memA, regsA]; exact badTail
  have stack : a3.regs.get .rsp = b3.regs.get .rsp := by rw [regsA, regsB, sameStack]
  have retA : canonical (a3.mem.readSize .q (a3.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [memA, regsA]; exact returnA
  have retB : canonical (b3.mem.readSize .q (b3.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [memB, regsB]; exact returnB
  have readableA : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, a3.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsA.readable p := by rw [regsA]; exact readA
  have readableB : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, b3.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsB.readable p := by rw [regsB]; exact readB
  obtain ⟨endEvents, endA, endB, statusA, statusB, endMemA, endMemB⟩ := paired_invalid_scan_return a3 b3 cz.pcA cz.pcB cz.imageA cz.imageB
    entryA entryB cz.aliveA cz.aliveB cz.inputSame cz.inputA cz.inputB bad cz.sameTail invalidTarget
    stack retA retB readableA readableB
  exact ⟨ex ++ ey ++ ez ++ endEvents, ((ax.append ay).append az).append endA,
    ((bx.append by').append bz).append endB, statusA, statusB, endMemA.trans memA, endMemB.trans memB⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem paired_invalid_load_return {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x17#64) (pcB : b.rip = base + 0x17#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none)
    (sameInput : a.regs.get .rbx = b.regs.get .rbx)
    (headerA : (a.mem.readSize .b (a.regs.get .rbx)) &&& 255#64 = 192#64)
    (headerB : (b.mem.readSize .b (b.regs.get .rbx)) &&& 255#64 = 192#64)
    (sameByte : a.mem.readSize .b (a.regs.get .rbx) = b.mem.readSize .b (b.regs.get .rbx))
    (inputA : ∀ j < 48, canonical (a.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsA.readable (a.regs.get .rbx + BitVec.ofNat 64 j))
    (inputB : ∀ j < 48, canonical (b.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsB.readable (b.regs.get .rbx + BitVec.ofNat 64 j))
    (badTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rbx))) 1 ≠ true)
    (sameTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rbx))) 1 =
      EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView b.mem) (b.regs.get .rbx))) 1)
    (invalidTarget : canonical (base + 0x3ea#64) = true)
    (finiteTarget : canonical (base + 0x117#64) = true)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (returnA : canonical (a.mem.readSize .q (a.regs.get .rsp + 216#64 + 48#64)) = true)
    (returnB : canonical (b.mem.readSize .q (b.regs.get .rsp + 216#64 + 48#64)) = true)
    (readA : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, a.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p → canonical p = true ∧ rightsA.readable p)
    (readB : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, b.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p → canonical p = true ∧ rightsB.readable p) :
    let a' := step readHeader a
    let b' := step readHeader b
    let x := HeaderTest.compressed
    let y := HeaderTest.infinity
    let z := HeaderTest.infinityHeader
    let a3 := execute [z.check, z.branch] (execute [y.check, y.branch] (execute [x.check, x.branch] a'))
    let b3 := execute [z.check, z.branch] (execute [y.check, y.branch] (execute [x.check, x.branch] b'))
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events
      (execute (ReturnLane false) (execute tailDecision (execute tailScan a3))) ∧
      LinkedReplay (wrapperFamily base) rightsB b events
      (execute (ReturnLane false) (execute tailDecision (execute tailScan b3))) ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan a3))).regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan b3))).regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan a3))).mem = a.mem ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan b3))).mem = b.mem := by
  let a' := step readHeader a
  let b' := step readHeader b
  have firstA : canonical (a.regs.get .rbx) = true ∧ rightsA.readable (a.regs.get .rbx) := by
    simpa using inputA 0 (by decide)
  have firstB : canonical (b.regs.get .rbx) = true ∧ rightsB.readable (b.regs.get .rbx) := by
    simpa using inputB 0 (by decide)
  obtain ⟨loadEvents, loadA, loadB, ha, hb, _⟩ := paired_header_load a b pcA pcB imageA imageB
    entryA entryB aliveA aliveB sameInput sameByte firstA firstB
  have inA : a'.regs.get .rbx = a.regs.get .rbx := by rw [ha.registers]; simp [Regs.get_set_ne]
  have inB : b'.regs.get .rbx = b.regs.get .rbx := by rw [hb.registers]; simp [Regs.get_set_ne]
  have spA : a'.regs.get .rsp = a.regs.get .rsp := by rw [ha.registers]; simp [Regs.get_set_ne]
  have spB : b'.regs.get .rsp = b.regs.get .rsp := by rw [hb.registers]; simp [Regs.get_set_ne]
  have loadedA : loaded x86Instructions base a' := by
    intro i hi
    change UInt8.ofBitVec (a'.mem.read _) = _
    rw [ha.memory]
    exact imageA i hi
  have loadedB : loaded x86Instructions base b' := by
    intro i hi
    change UInt8.ofBitVec (b'.mem.read _) = _
    rw [hb.memory]
    exact imageB i hi
  have cur : InfinityCursor base rightsA rightsB 0x1b a' b' := by
    refine ⟨?_, ?_, loadedA, loadedB, ha.live, hb.live, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha.pc, pcA, BitVec.add_assoc]; rfl
    · rw [hb.pc, pcB, BitVec.add_assoc]; rfl
    · rw [ha.header]; exact headerA
    · rw [hb.header]; exact headerB
    · rw [inA, inB]; exact sameInput
    · rw [ha.memory, hb.memory, inA, inB]; exact sameTail
    · rw [inA]; exact inputA
    · rw [inB]; exact inputB
  have bad : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a'.mem) (a'.regs.get .rbx))) 1 ≠ true := by
    rw [ha.memory, inA]; exact badTail
  have stack : a'.regs.get .rsp = b'.regs.get .rsp := by rw [spA, spB, sameStack]
  have retA : canonical (a'.mem.readSize .q (a'.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [ha.memory, spA]; exact returnA
  have retB : canonical (b'.mem.readSize .q (b'.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [hb.memory, spB]; exact returnB
  have readableA : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, a'.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsA.readable p := by rw [spA]; exact readA
  have readableB : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, b'.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsB.readable p := by rw [spB]; exact readB
  obtain ⟨endEvents, endA, endB, statusA, statusB, endMemA, endMemB⟩ := paired_invalid_header_return a' b' cur entryA entryB bad
    invalidTarget finiteTarget stack retA retB readableA readableB
  exact ⟨loadEvents ++ endEvents, loadA.append endA, loadB.append endB, statusA, statusB, endMemA.trans ha.memory, endMemB.trans hb.memory⟩

end Crypto.BlsG1Uncompress.X86_64
