import Proofs.BlsG1Uncompress.X86InfinityJump
import Proofs.BlsG1Uncompress.X86ReturnReplay

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem paired_infinity_stores_return {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x70#64) (pcB : b.rip = base + 0x70#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp) (sameOutput : a.regs.get .rbp = b.regs.get .rbp)
    (gxA : DataGrants rightsA OneSite.infinityX.code a) (gxB : DataGrants rightsB OneSite.infinityX.code b)
    (gyA : DataGrants rightsA OneSite.infinityY.code (execute OneSite.infinityX.code a))
    (gyB : DataGrants rightsB OneSite.infinityY.code (execute OneSite.infinityX.code b))
    (gzA : DataGrants rightsA zeroCode (execute OneSite.infinityY.code (execute OneSite.infinityX.code a)))
    (gzB : DataGrants rightsB zeroCode (execute OneSite.infinityY.code (execute OneSite.infinityX.code b)))
    (target : canonical (base + 0x3d3#64) = true)
    (returnA : canonical ((execute zeroCode (execute OneSite.infinityY.code (execute OneSite.infinityX.code a))).mem.readSize .q
      (a.regs.get .rsp + 216#64 + 48#64)) = true)
    (returnB : canonical ((execute zeroCode (execute OneSite.infinityY.code (execute OneSite.infinityX.code b))).mem.readSize .q
      (b.regs.get .rsp + 216#64 + 48#64)) = true)
    (readA : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, a.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p → canonical p = true ∧ rightsA.readable p)
    (readB : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, b.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p → canonical p = true ∧ rightsB.readable p) :
    let a1 := execute OneSite.infinityX.code a
    let b1 := execute OneSite.infinityX.code b
    let a2 := execute OneSite.infinityY.code a1
    let b2 := execute OneSite.infinityY.code b1
    let a3 := execute zeroCode a2
    let b3 := execute zeroCode b2
    let a4 := step infinityJump a3
    let b4 := step infinityJump b3
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute (ReturnLane true) a4) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute (ReturnLane true) b4) ∧
      (execute (ReturnLane true) a4).regs.get .rax = 0#64 ∧ (execute (ReturnLane true) b4).regs.get .rax = 0#64 := by
  let x := OneSite.infinityX
  let y := OneSite.infinityY
  let a1 := execute x.code a
  let b1 := execute x.code b
  let a2 := execute y.code a1
  let b2 := execute y.code b1
  let a3 := execute zeroCode a2
  let b3 := execute zeroCode b2
  let a4 := step infinityJump a3
  let b4 := step infinityJump b3
  obtain ⟨storeEvents, storeA, storeB, nextA, nextB, loadedA, loadedB⟩ :=
    paired_infinity_stores a b pcA pcB imageA imageB entryA entryB liveA liveB sameStack sameOutput gxA gxB gyA gyB gzA gzB
  have xa := one_replay_frame x base a liveA pcA
  have xb := one_replay_frame x base b liveB pcB
  have ypcA : a1.rip = base + BitVec.ofNat 64 y.offset := by
    rw [xa.2.2.2, pcA]; simp [x, y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have ypcB : b1.rip = base + BitVec.ofNat 64 y.offset := by
    rw [xb.2.2.2, pcB]; simp [x, y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have ya := one_replay_frame y base a1 xa.2.2.1 ypcA
  have yb := one_replay_frame y base b1 xb.2.2.1 ypcB
  have aliveA := zero_replay_live a2 ya.2.2.1
  have aliveB := zero_replay_live b2 yb.2.2.1
  have spA : a3.regs.get .rsp = a.regs.get .rsp := (zero_replay_frame a2 ya.2.2.1).1.trans (ya.1.trans xa.1)
  have spB : b3.regs.get .rsp = b.regs.get .rsp := (zero_replay_frame b2 yb.2.2.1).1.trans (yb.1.trans xb.1)
  obtain ⟨jumpEvents, jumpA, jumpB, jpA, jpB⟩ := paired_infinity_jump a3 b3 nextA nextB loadedA loadedB
    entryA entryB aliveA aliveB target
  have destA : canonical (a3.rip + 5#64 + 0x2bc#64) = true := by
    rw [nextA]; simpa only [BitVec.add_assoc, show 0x112#64 + (5#64 + 0x2bc#64) = 0x3d3#64 from by decide] using target
  have destB : canonical (b3.rip + 5#64 + 0x2bc#64) = true := by
    rw [nextB]; simpa only [BitVec.add_assoc, show 0x112#64 + (5#64 + 0x2bc#64) = 0x3d3#64 from by decide] using target
  have effectA := infinity_jump_effect a3 aliveA destA
  have effectB := infinity_jump_effect b3 aliveB destB
  have loadedA' : loaded x86Instructions base a4 := by
    intro i hi
    change UInt8.ofBitVec (a4.mem.read _) = _
    dsimp only [a4]
    rw [effectA]
    exact loadedA i hi
  have loadedB' : loaded x86Instructions base b4 := by
    intro i hi
    change UInt8.ofBitVec (b4.mem.read _) = _
    dsimp only [b4]
    rw [effectB]
    exact loadedB i hi
  have activeA : a4.ms = none := by dsimp only [a4]; rw [effectA]; exact aliveA
  have activeB : b4.ms = none := by dsimp only [b4]; rw [effectB]; exact aliveB
  have retA : canonical (a4.mem.readSize .q (a4.regs.get .rsp + 216#64 + 48#64)) = true := by
    dsimp only [a4]; rw [effectA, spA]; exact returnA
  have retB : canonical (b4.mem.readSize .q (b4.regs.get .rsp + 216#64 + 48#64)) = true := by
    dsimp only [b4]; rw [effectB, spB]; exact returnB
  have stack : a4.regs.get .rsp = b4.regs.get .rsp := by dsimp only [a4, b4]; rw [effectA, effectB, spA, spB, sameStack]
  have grantA : DataGrants rightsA (ReturnLane true) a4 := by
    apply return_grants rightsA true a4 activeA
    dsimp only [a4]; rw [effectA, spA]; exact readA
  have grantB : DataGrants rightsB (ReturnLane true) b4 := by
    apply return_grants rightsB true b4 activeB
    dsimp only [b4]; rw [effectB, spB]; exact readB
  have returnPcA : a4.rip = base + BitVec.ofNat 64 (returnOffset true) := jpA
  have returnPcB : b4.rip = base + BitVec.ofNat 64 (returnOffset true) := jpB
  obtain ⟨returnEvents, endA, endB⟩ := paired_return_linked true a4 b4 returnPcA returnPcB loadedA' loadedB'
    entryA entryB activeA activeB retA retB stack grantA grantB
  exact ⟨storeEvents ++ jumpEvents ++ returnEvents, (storeA.append jumpA).append endA,
    (storeB.append jumpB).append endB, (return_effect true a4 activeA retA).1, (return_effect true b4 activeB retB).1⟩

end Crypto.BlsG1Uncompress.X86_64
