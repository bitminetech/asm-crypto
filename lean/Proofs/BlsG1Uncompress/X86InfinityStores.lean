import Proofs.BlsG1Uncompress.X86ZeroReplay

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem paired_infinity_stores {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x70#64) (pcB : b.rip = base + 0x70#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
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
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute zeroCode a2) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute zeroCode b2) ∧
      (execute zeroCode a2).rip = base + 0x112#64 ∧ (execute zeroCode b2).rip = base + 0x112#64 ∧
      loaded x86Instructions base (execute zeroCode a2) ∧ loaded x86Instructions base (execute zeroCode b2) := by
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
  obtain ⟨ex, ax, bx, ia, ib⟩ := paired_one_linked x a b xpcA xpcB imageA imageB entryA entryB
    liveA liveB sameStack sameOutput gxA gxB
  have ypcA : a1.rip = base + BitVec.ofNat 64 y.offset := by
    rw [xa.2.2.2, pcA]; simp [x, y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have ypcB : b1.rip = base + BitVec.ofNat 64 y.offset := by
    rw [xb.2.2.2, pcB]; simp [x, y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have stack1 : a1.regs.get .rsp = b1.regs.get .rsp := by rw [xa.1, xb.1, sameStack]
  have output1 : a1.regs.get .rbp = b1.regs.get .rbp := by rw [xa.2.1, xb.2.1, sameOutput]
  have ya := one_replay_frame y base a1 xa.2.2.1 ypcA
  have yb := one_replay_frame y base b1 xb.2.2.1 ypcB
  obtain ⟨ey, ay, by', ja, jb⟩ := paired_one_linked y a1 b1 ypcA ypcB ia ib entryA entryB
    xa.2.2.1 xb.2.2.1 stack1 output1 gyA gyB
  have zpcA : a2.rip = base + 0xe2#64 := by
    rw [ya.2.2.2, ypcA]; simp [y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have zpcB : b2.rip = base + 0xe2#64 := by
    rw [yb.2.2.2, ypcB]; simp [y, OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have output2 : a2.regs.get .rbp = b2.regs.get .rbp := by rw [ya.2.1, yb.2.1, output1]
  obtain ⟨ez, az, bz, ka, kb⟩ := paired_zero_linked a2 b2 zpcA zpcB ja jb entryA entryB
    ya.2.2.1 yb.2.2.1 output2 gzA gzB
  have finalA : (execute zeroCode a2).rip = base + 0x112#64 := by
    rw [zero_replay_pc a2 ya.2.2.1, zpcA, BitVec.add_assoc]; rfl
  have finalB : (execute zeroCode b2).rip = base + 0x112#64 := by
    rw [zero_replay_pc b2 yb.2.2.1, zpcB, BitVec.add_assoc]; rfl
  exact ⟨ex ++ ey ++ ez, (ax.append ay).append az, (bx.append by').append bz, finalA, finalB, ka, kb⟩

end Crypto.BlsG1Uncompress.X86_64
