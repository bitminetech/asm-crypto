import Proofs.BlsG1Uncompress.X86InfinityStoreReturn
import Proofs.BlsG1Uncompress.X86TailBranch

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem paired_valid_infinity_scan_return {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x42#64) (pcB : b.rip = base + 0x42#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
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
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute (ReturnLane true) (step infinityJump a3)) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute (ReturnLane true) (step infinityJump b3)) ∧
      (execute (ReturnLane true) (step infinityJump a3)).regs.get .rax = 0#64 ∧
      (execute (ReturnLane true) (step infinityJump b3)).regs.get .rax = 0#64 := by
  let a0 := execute tailScan a
  let b0 := execute tailScan b
  let a' := execute tailDecision a0
  let b' := execute tailDecision b0
  obtain ⟨prefixEvents, pathA, pathB, sa, sb, ra, rb, _⟩ := paired_scan_and_tail a b pcA pcB imageA imageB
    entryA entryB liveA liveB sameInput inputA inputB sameTail invalidTarget
  have zeroA : a0.regs.get .rax = 0#64 := (scanned_infinity_bytes a liveA).mpr validTail
  have zeroB : b0.regs.get .rax = 0#64 := (scanned_infinity_bytes b liveB).mpr (sameTail.symm.trans validTail)
  dsimp only [a0] at zeroA
  dsimp only [b0] at zeroB
  have nextA : a'.rip = base + 0x70#64 := by rw [ra.pc, sa.pc, pcA]; simp [zeroA, BitVec.add_assoc]
  have nextB : b'.rip = base + 0x70#64 := by rw [rb.pc, sb.pc, pcB]; simp [zeroB, BitVec.add_assoc]
  have loadedA : loaded x86Instructions base a' := by
    intro i hi
    change UInt8.ofBitVec (a'.mem.read _) = _
    rw [ra.memory, sa.memory]
    exact imageA i hi
  have loadedB : loaded x86Instructions base b' := by
    intro i hi
    change UInt8.ofBitVec (b'.mem.read _) = _
    rw [rb.memory, sb.memory]
    exact imageB i hi
  have stack : a'.regs.get .rsp = b'.regs.get .rsp := by rw [ra.registers, rb.registers, sa.stack, sb.stack, sameStack]
  have output : a'.regs.get .rbp = b'.regs.get .rbp := by rw [ra.registers, rb.registers, sa.output, sb.output, sameOutput]
  obtain ⟨gxA, gxB, gyA, gyB, gzA, gzB, retA, retB, readA, readB⟩ := requirements
  obtain ⟨endEvents, endA, endB, statusA, statusB⟩ := paired_infinity_stores_return a' b' nextA nextB
    loadedA loadedB entryA entryB ra.live rb.live stack output gxA gxB gyA gyB gzA gzB successTarget retA retB readA readB
  exact ⟨prefixEvents ++ endEvents, pathA.append endA, pathB.append endB, statusA, statusB⟩

end Crypto.BlsG1Uncompress.X86_64
