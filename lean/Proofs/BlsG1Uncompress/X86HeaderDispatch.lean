import Proofs.BlsG1Uncompress.X86HeaderLoadReplay

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem paired_load_and_compressed_test {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x17#64) (pcB : b.rip = base + 0x17#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none) (sameInput : a.regs.get .rbx = b.regs.get .rbx)
    (sameByte : a.mem.readSize .b (a.regs.get .rbx) = b.mem.readSize .b (b.regs.get .rbx))
    (readA : canonical (a.regs.get .rbx) = true ∧ rightsA.readable (a.regs.get .rbx))
    (readB : canonical (b.regs.get .rbx) = true ∧ rightsB.readable (b.regs.get .rbx))
    (target : canonical (base + 0x3ea#64) = true) :
    let t := HeaderTest.compressed
    let a' := step readHeader a
    let b' := step readHeader b
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute [t.check, t.branch] a') ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute [t.check, t.branch] b') ∧
      HeaderRead a a' ∧ HeaderRead b b' ∧ HeaderRoute a' (execute [t.check, t.branch] a') t ∧
      HeaderRoute b' (execute [t.check, t.branch] b') t ∧
      (execute [t.check, t.branch] a').rip = (execute [t.check, t.branch] b').rip := by
  let a' := step readHeader a
  let b' := step readHeader b
  obtain ⟨loadEvents, loadA, loadB, readOutA, readOutB, sameHeader⟩ :=
    paired_header_load a b pcA pcB imageA imageB entryA entryB aliveA aliveB sameInput sameByte readA readB
  have nextA : a'.rip = base + BitVec.ofNat 64 HeaderTest.compressed.offset := by
    rw [readOutA.pc, pcA, BitVec.add_assoc]
    rfl
  have nextB : b'.rip = base + BitVec.ofNat 64 HeaderTest.compressed.offset := by
    rw [readOutB.pc, pcB, BitVec.add_assoc]
    rfl
  have loadedA : loaded x86Instructions base a' := by
    intro i inside
    change UInt8.ofBitVec (a'.mem.read _) = _
    rw [readOutA.memory]
    exact imageA i inside
  have loadedB : loaded x86Instructions base b' := by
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
  obtain ⟨branchEvents, branchA, branchB, routeA, routeB, sameNext⟩ :=
    paired_header_linked HeaderTest.compressed a' b' nextA nextB loadedA loadedB entryA entryB
      readOutA.live readOutB.live sameHeader targetA targetB
  exact ⟨loadEvents ++ branchEvents, loadA.append branchA, loadB.append branchB,
    readOutA, readOutB, routeA, routeB, sameNext⟩

end Crypto.BlsG1Uncompress.X86_64
