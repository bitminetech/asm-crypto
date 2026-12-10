import Proofs.BlsG1Uncompress.X86ProfileInfinityDispatch
import Proofs.BlsG1Uncompress.X86FiniteFinish
import Proofs.BlsG1Uncompress.X86InfinityScanReturn

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

theorem profile_zero_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0xe2 zeroCode = true := by
  cases fast <;> decide +kernel

theorem profile_paired_zero_linked (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0xe2#64) (pcB : b.rip = base + 0xe2#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none) (sameOutput : a.regs.get .rbp = b.regs.get .rbp)
    (grantsA : DataGrants rightsA zeroCode a) (grantsB : DataGrants rightsB zeroCode b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute zeroCode a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute zeroCode b) ∧
      loaded (profileWrapperBytes fast) base (execute zeroCode a) ∧ loaded (profileWrapperBytes fast) base (execute zeroCode b) ∧ events.length = zeroCode.length := by
  obtain ⟨ea, runA⟩ := wrapper_replay_image (profile_zero_checked fast) pcA imageA entryA grantsA (zero_replay_live a liveA)
  obtain ⟨eb, runB⟩ := wrapper_replay_image (profile_zero_checked fast) pcB imageB entryB grantsB (zero_replay_live b liveB)
  have same : ea = eb := by
    rw [replay_observes runA, replay_observes runB,
      zero_observations_public a b liveA liveB (pcA.trans pcB.symm) sameOutput]
  exact ⟨ea, profile_wrapper_linked runA, same ▸ profile_wrapper_linked runB,
    (profile_wrapper_linked runA).keeps_code ⟨entryA.code, entryA.separate⟩ imageA, (profile_wrapper_linked runB).keeps_code ⟨entryB.code, entryB.separate⟩ imageB, by rw [replay_observes runA, wrapper_observations_length]⟩

theorem profile_paired_infinity_stores (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x70#64) (pcB : b.rip = base + 0x70#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp) (sameOutput : a.regs.get .rbp = b.regs.get .rbp)
    (gxA : DataGrants rightsA OneSite.infinityX.code a) (gxB : DataGrants rightsB OneSite.infinityX.code b)
    (gyA : DataGrants rightsA OneSite.infinityY.code (execute OneSite.infinityX.code a))
    (gyB : DataGrants rightsB OneSite.infinityY.code (execute OneSite.infinityX.code b))
    (gzA : DataGrants rightsA zeroCode (execute OneSite.infinityY.code (execute OneSite.infinityX.code a)))
    (gzB : DataGrants rightsB zeroCode (execute OneSite.infinityY.code (execute OneSite.infinityX.code b))) :
    let a1 := execute OneSite.infinityX.code a
    let b1 := execute OneSite.infinityX.code b
    let a2 := execute OneSite.infinityY.code a1
    let b2 := execute OneSite.infinityY.code b1
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute zeroCode a2) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute zeroCode b2) ∧
      (execute zeroCode a2).rip = base + 0x112#64 ∧ (execute zeroCode b2).rip = base + 0x112#64 ∧
      loaded (profileWrapperBytes fast) base (execute zeroCode a2) ∧ loaded (profileWrapperBytes fast) base (execute zeroCode b2) ∧
      events.length = (OneSite.code .infinityX).length + (OneSite.code .infinityY).length + zeroCode.length := by
  let x := OneSite.infinityX
  let y := OneSite.infinityY
  let a1 := execute x.code a
  let b1 := execute x.code b
  let a2 := execute y.code a1
  let b2 := execute y.code b1
  have xpcA : a.rip = base + BitVec.ofNat 64 x.offset := pcA
  have xpcB : b.rip = base + BitVec.ofNat 64 x.offset := pcB
  have xa := one_replay_frame x base a liveA xpcA
  have xb := one_replay_frame x base b liveB xpcB
  obtain ⟨ex, ax, bx, countX⟩ := profile_one_paired fast x a b xpcA xpcB imageA imageB entryA entryB
    liveA liveB sameStack sameOutput gxA gxB
  have ia := ax.keeps_code ⟨entryA.code, entryA.separate⟩ imageA
  have ib := bx.keeps_code ⟨entryB.code, entryB.separate⟩ imageB
  have ypcA : a1.rip = base + BitVec.ofNat 64 y.offset := by
    rw [xa.2.2.2, pcA]; simp [x, y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have ypcB : b1.rip = base + BitVec.ofNat 64 y.offset := by
    rw [xb.2.2.2, pcB]; simp [x, y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have stack1 : a1.regs.get .rsp = b1.regs.get .rsp := by rw [xa.1, xb.1, sameStack]
  have output1 : a1.regs.get .rbp = b1.regs.get .rbp := by rw [xa.2.1, xb.2.1, sameOutput]
  have ya := one_replay_frame y base a1 xa.2.2.1 ypcA
  have yb := one_replay_frame y base b1 xb.2.2.1 ypcB
  obtain ⟨ey, ay, by', countY⟩ := profile_one_paired fast y a1 b1 ypcA ypcB ia ib entryA entryB
    xa.2.2.1 xb.2.2.1 stack1 output1 gyA gyB
  have ja := ay.keeps_code ⟨entryA.code, entryA.separate⟩ ia
  have jb := by'.keeps_code ⟨entryB.code, entryB.separate⟩ ib
  have zpcA : a2.rip = base + 0xe2#64 := by
    rw [ya.2.2.2, ypcA]; simp [y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have zpcB : b2.rip = base + 0xe2#64 := by
    rw [yb.2.2.2, ypcB]; simp [y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have output2 : a2.regs.get .rbp = b2.regs.get .rbp := by rw [ya.2.1, yb.2.1, output1]
  obtain ⟨ez, az, bz, ka, kb, countZ⟩ := profile_paired_zero_linked fast a2 b2 zpcA zpcB ja jb entryA entryB
    ya.2.2.1 yb.2.2.1 output2 gzA gzB
  have finalA : (execute zeroCode a2).rip = base + 0x112#64 := by
    rw [zero_replay_pc a2 ya.2.2.1, zpcA, BitVec.add_assoc]; rfl
  have finalB : (execute zeroCode b2).rip = base + 0x112#64 := by
    rw [zero_replay_pc b2 yb.2.2.1, zpcB, BitVec.add_assoc]; rfl
  exact ⟨ex ++ ey ++ ez, (ax.append ay).append az, (bx.append by').append bz, finalA, finalB, ka, kb, by simp only [List.length_append, countX, countY, countZ]; rfl⟩

theorem profile_paired_infinity_stores_return (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x70#64) (pcB : b.rip = base + 0x70#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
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
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute (ReturnLane true) a4) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute (ReturnLane true) b4) ∧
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
  obtain ⟨storeEvents, storeA, storeB, nextA, nextB, loadedA, loadedB, _⟩ :=
    profile_paired_infinity_stores fast a b pcA pcB imageA imageB entryA entryB liveA liveB sameStack sameOutput gxA gxB gyA gyB gzA gzB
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
  obtain ⟨jumpEvents, jumpA, jumpB, jpA, jpB, _⟩ := profile_paired_infinity_jump fast a3 b3 nextA nextB loadedA loadedB
    entryA entryB aliveA aliveB target
  have destA : canonical (a3.rip + 5#64 + 0x2bc#64) = true := by
    rw [nextA]; simpa only [BitVec.add_assoc, show 0x112#64 + (5#64 + 0x2bc#64) = 0x3d3#64 from by decide] using target
  have destB : canonical (b3.rip + 5#64 + 0x2bc#64) = true := by
    rw [nextB]; simpa only [BitVec.add_assoc, show 0x112#64 + (5#64 + 0x2bc#64) = 0x3d3#64 from by decide] using target
  have effectA := infinity_jump_effect a3 aliveA destA
  have effectB := infinity_jump_effect b3 aliveB destB
  have loadedA' : loaded (profileWrapperBytes fast) base a4 := by
    intro i hi
    change UInt8.ofBitVec (a4.mem.read _) = _
    dsimp only [a4]
    rw [effectA]
    exact loadedA i hi
  have loadedB' : loaded (profileWrapperBytes fast) base b4 := by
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
  obtain ⟨returnEvents, endA, endB, _⟩ := profile_return_paired fast true a4 b4 returnPcA returnPcB loadedA' loadedB'
    entryA entryB activeA activeB retA retB stack grantA grantB
  exact ⟨storeEvents ++ jumpEvents ++ returnEvents, (storeA.append jumpA).append endA,
    (storeB.append jumpB).append endB, (return_effect true a4 activeA retA).1, (return_effect true b4 activeB retB).1⟩

end Crypto.BlsG1Uncompress.X86_64
