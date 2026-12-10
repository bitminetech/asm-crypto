import Proofs.BlsG1Uncompress.X86ProfileInfinityStores
import Proofs.BlsG1Uncompress.X86InvalidTailReturn

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

theorem profile_paired_scan_and_tail (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x42#64) (pcB : b.rip = base + 0x42#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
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
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute tailDecision a') ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute tailDecision b') ∧
      Scanned a a' ∧ Scanned b b' ∧ TailRouted a' (execute tailDecision a') ∧
      TailRouted b' (execute tailDecision b') ∧ (execute tailDecision a').rip = (execute tailDecision b').rip ∧ events.length = tailScan.length + 2 := by
  let a' := execute tailScan a
  let b' := execute tailScan b
  obtain ⟨scanEvents, scanA, scanB, resultA, resultB, countScan⟩ := profile_paired_scan_linked fast a b pcA pcB imageA imageB
    entryA entryB aliveA aliveB sameInput inputA inputB
  have nextA : a'.rip = base + 0x67#64 := by rw [resultA.pc, pcA, BitVec.add_assoc]; rfl
  have nextB : b'.rip = base + 0x67#64 := by rw [resultB.pc, pcB, BitVec.add_assoc]; rfl
  have loadedA : loaded (profileWrapperBytes fast) base a' := by
    intro i inside
    change UInt8.ofBitVec (a'.mem.read _) = _
    rw [resultA.memory]
    exact imageA i inside
  have loadedB : loaded (profileWrapperBytes fast) base b' := by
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
  obtain ⟨tailEvents, tailA, tailB, routeA, routeB, sameNext, countTail⟩ :=
    profile_paired_tail_linked fast a' b' nextA nextB loadedA loadedB entryA entryB resultA.live resultB.live zeroSame targetA targetB
  exact ⟨scanEvents ++ tailEvents, scanA.append tailA, scanB.append tailB, resultA, resultB, routeA, routeB, sameNext, by simp only [List.length_append, countScan, countTail]⟩

theorem profile_paired_valid_infinity_scan_return (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x42#64) (pcB : b.rip = base + 0x42#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameInput : a.regs.get .rbx = b.regs.get .rbx)
    (inputA : ∀ j < 48, canonical (a.regs.get .rbx + BitVec.ofNat 64 j) = true ∧ rightsA.readable (a.regs.get .rbx + BitVec.ofNat 64 j))
    (inputB : ∀ j < 48, canonical (b.regs.get .rbx + BitVec.ofNat 64 j) = true ∧ rightsB.readable (b.regs.get .rbx + BitVec.ofNat 64 j))
    (validTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rbx))) 1 = true)
    (sameTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rbx))) 1 =
      EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView b.mem) (b.regs.get .rbx))) 1)
    (invalidTarget : canonical (base + 0x3ea#64) = true) (successTarget : canonical (base + 0x3d3#64) = true)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp) (sameOutput : a.regs.get .rbp = b.regs.get .rbp)
    (requirements :
      let a' := execute tailDecision (execute tailScan a)
      let b' := execute tailDecision (execute tailScan b)
      let a1 := execute OneSite.infinityX.code a'
      let b1 := execute OneSite.infinityX.code b'
      let a2 := execute OneSite.infinityY.code a1
      let b2 := execute OneSite.infinityY.code b1
      DataGrants rightsA OneSite.infinityX.code a' ∧ DataGrants rightsB OneSite.infinityX.code b' ∧
      DataGrants rightsA OneSite.infinityY.code a1 ∧ DataGrants rightsB OneSite.infinityY.code b1 ∧
      DataGrants rightsA zeroCode a2 ∧ DataGrants rightsB zeroCode b2 ∧
      canonical ((execute zeroCode a2).mem.readSize .q (a'.regs.get .rsp + 216#64 + 48#64)) = true ∧
      canonical ((execute zeroCode b2).mem.readSize .q (b'.regs.get .rsp + 216#64 + 48#64)) = true ∧
      (∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte ⟨false, a'.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p → canonical p = true ∧ rightsA.readable p) ∧
      (∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte ⟨false, b'.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p → canonical p = true ∧ rightsB.readable p)) :
    let a' := execute tailDecision (execute tailScan a)
    let b' := execute tailDecision (execute tailScan b)
    let a3 := execute zeroCode (execute OneSite.infinityY.code (execute OneSite.infinityX.code a'))
    let b3 := execute zeroCode (execute OneSite.infinityY.code (execute OneSite.infinityX.code b'))
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute (ReturnLane true) (step infinityJump a3)) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute (ReturnLane true) (step infinityJump b3)) ∧
      (execute (ReturnLane true) (step infinityJump a3)).regs.get .rax = 0#64 ∧
      (execute (ReturnLane true) (step infinityJump b3)).regs.get .rax = 0#64 := by
  let a0 := execute tailScan a
  let b0 := execute tailScan b
  let a' := execute tailDecision a0
  let b' := execute tailDecision b0
  obtain ⟨prefixEvents, pathA, pathB, sa, sb, ra, rb, _, _⟩ := profile_paired_scan_and_tail fast a b pcA pcB imageA imageB
    entryA entryB liveA liveB sameInput inputA inputB sameTail invalidTarget
  have zeroA : a0.regs.get .rax = 0#64 := (scanned_infinity_bytes a liveA).mpr validTail
  have zeroB : b0.regs.get .rax = 0#64 := (scanned_infinity_bytes b liveB).mpr (sameTail.symm.trans validTail)
  dsimp only [a0] at zeroA
  dsimp only [b0] at zeroB
  have nextA : a'.rip = base + 0x70#64 := by rw [ra.pc, sa.pc, pcA]; simp [zeroA, BitVec.add_assoc]
  have nextB : b'.rip = base + 0x70#64 := by rw [rb.pc, sb.pc, pcB]; simp [zeroB, BitVec.add_assoc]
  have loadedA : loaded (profileWrapperBytes fast) base a' := by
    intro i hi
    change UInt8.ofBitVec (a'.mem.read _) = _
    rw [ra.memory, sa.memory]
    exact imageA i hi
  have loadedB : loaded (profileWrapperBytes fast) base b' := by
    intro i hi
    change UInt8.ofBitVec (b'.mem.read _) = _
    rw [rb.memory, sb.memory]
    exact imageB i hi
  have stack : a'.regs.get .rsp = b'.regs.get .rsp := by rw [ra.registers, rb.registers, sa.stack, sb.stack, sameStack]
  have output : a'.regs.get .rbp = b'.regs.get .rbp := by rw [ra.registers, rb.registers, sa.output, sb.output, sameOutput]
  obtain ⟨gxA, gxB, gyA, gyB, gzA, gzB, retA, retB, readA, readB⟩ := requirements
  obtain ⟨endEvents, endA, endB, statusA, statusB⟩ := profile_paired_infinity_stores_return fast a' b' nextA nextB
    loadedA loadedB entryA entryB ra.live rb.live stack output gxA gxB gyA gyB gzA gzB successTarget retA retB readA readB
  exact ⟨prefixEvents ++ endEvents, pathA.append endA, pathB.append endB, statusA, statusB⟩

theorem profile_paired_invalid_tail_return (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x67#64) (pcB : b.rip = base + 0x67#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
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
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute (ReturnLane false) a') ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute (ReturnLane false) b') ∧
      (execute (ReturnLane false) a').regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) b').regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) a').mem = a.mem ∧ (execute (ReturnLane false) b').mem = b.mem := by
  let a' := execute tailDecision a
  let b' := execute tailDecision b
  obtain ⟨prefixEvents, runA, runB, ra, rb, _, _⟩ := profile_paired_tail_linked fast a b pcA pcB imageA imageB entryA entryB
    aliveA aliveB (by simp [badA, badB]) targetA targetB
  have nextA : a'.rip = base + BitVec.ofNat 64 (returnOffset false) := by
    rw [ra.pc, pcA]; simp [badA, returnOffset, BitVec.add_assoc]
  have nextB : b'.rip = base + BitVec.ofNat 64 (returnOffset false) := by
    rw [rb.pc, pcB]; simp [badB, returnOffset, BitVec.add_assoc]
  have loadedA : loaded (profileWrapperBytes fast) base a' := by
    intro i hi
    change UInt8.ofBitVec (a'.mem.read _) = _
    rw [ra.memory]
    exact imageA i hi
  have loadedB : loaded (profileWrapperBytes fast) base b' := by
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
  obtain ⟨suffixEvents, endA, endB, _⟩ := profile_return_paired fast false a' b' nextA nextB loadedA loadedB
    entryA entryB ra.live rb.live retA retB stack grantA grantB
  exact ⟨prefixEvents ++ suffixEvents, runA.append endA, runB.append endB,
    (return_effect false a' ra.live retA).1, (return_effect false b' rb.live retB).1,
    (return_effect false a' ra.live retA).2.2.2.1.trans ra.memory,
    (return_effect false b' rb.live retB).2.2.2.1.trans rb.memory⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem profile_paired_invalid_scan_return (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x42#64) (pcB : b.rip = base + 0x42#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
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
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events
      (execute (ReturnLane false) (execute tailDecision a')) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events
      (execute (ReturnLane false) (execute tailDecision b')) ∧
      (execute (ReturnLane false) (execute tailDecision a')).regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) (execute tailDecision b')).regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) (execute tailDecision a')).mem = a.mem ∧
      (execute (ReturnLane false) (execute tailDecision b')).mem = b.mem := by
  let a' := execute tailScan a
  let b' := execute tailScan b
  obtain ⟨scanEvents, scanA, scanB, sa, sb, _⟩ := profile_paired_scan_linked fast a b pcA pcB imageA imageB
    entryA entryB aliveA aliveB sameInput inputA inputB
  have nextA : a'.rip = base + 0x67#64 := by rw [sa.pc, pcA, BitVec.add_assoc]; rfl
  have nextB : b'.rip = base + 0x67#64 := by rw [sb.pc, pcB, BitVec.add_assoc]; rfl
  have loadedA : loaded (profileWrapperBytes fast) base a' := by
    intro i hi
    change UInt8.ofBitVec (a'.mem.read _) = _
    rw [sa.memory]
    exact imageA i hi
  have loadedB : loaded (profileWrapperBytes fast) base b' := by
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
  obtain ⟨endEvents, endA, endB, statusA, statusB, memA, memB⟩ := profile_paired_invalid_tail_return fast a' b' nextA nextB loadedA loadedB
    entryA entryB sa.live sb.live badA badB targetA targetB stack retA retB readableA readableB
  exact ⟨scanEvents ++ endEvents, scanA.append endA, scanB.append endB, statusA, statusB, memA.trans sa.memory, memB.trans sb.memory⟩

end Crypto.BlsG1Uncompress.X86_64
