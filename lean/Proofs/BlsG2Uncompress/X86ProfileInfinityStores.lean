import Proofs.BlsG2Uncompress.X86ProfileInfinityDispatch
import Proofs.BlsG2Uncompress.X86ZeroReplay

set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

structure StoreCursor (fast : Bool) (base : Val) (off : Nat) (a b : Cpu) : Prop where
  pcA : a.rip = base + BitVec.ofNat 64 off
  pcB : b.rip = base + BitVec.ofNat 64 off
  imageA : loaded (instructions fast) base a
  imageB : loaded (instructions fast) base b
  liveA : a.ms = none
  liveB : b.ms = none
  stack : a.regs.get .rsp = b.regs.get .rsp
  output : a.regs.get .rbp = b.regs.get .rbp

variable {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu}

theorem StoreCursor.one (site : OneSite) (cursor : StoreCursor fast base site.offset a b)
    (entryA : CodeAuthority (instructions fast) base rightsA) (entryB : CodeAuthority (instructions fast) base rightsB)
    (ga : DataGrants rightsA site.code a) (gb : DataGrants rightsB site.code b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute site.code a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute site.code b) ∧
      events.length = 14 ∧ StoreCursor fast base (site.offset + (7 + site.target.len + 46))
        (execute site.code a) (execute site.code b) := by
  obtain ⟨ev, left, right, length⟩ := profile_one_paired fast site a b cursor.pcA cursor.pcB
    cursor.imageA cursor.imageB entryA entryB cursor.liveA cursor.liveB cursor.stack cursor.output ga gb
  have x := one_replay_frame site base a cursor.liveA cursor.pcA
  have y := one_replay_frame site base b cursor.liveB cursor.pcB
  refine ⟨ev, left, right, length.trans ?_, ?_, ?_,
    left.keeps_code ⟨entryA.code, entryA.separate⟩ cursor.imageA,
    right.keeps_code ⟨entryB.code, entryB.separate⟩ cursor.imageB, x.2.2.1, y.2.2.1,
    x.1.trans (cursor.stack.trans y.1.symm), x.2.1.trans (cursor.output.trans y.2.1.symm)⟩
  · cases site <;> rfl
  · rw [x.2.2.2, cursor.pcA, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [y.2.2.2, cursor.pcB, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem StoreCursor.zero (site : ZeroSite) (cursor : StoreCursor fast base (zeroOffset site) a b)
    (entryA : CodeAuthority (instructions fast) base rightsA) (entryB : CodeAuthority (instructions fast) base rightsB)
    (ga : DataGrants rightsA (zeroCode site) a) (gb : DataGrants rightsB (zeroCode site) b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute (zeroCode site) a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute (zeroCode site) b) ∧
      events.length = 2 + 2 * site.words ∧ StoreCursor fast base (zeroOffset site + (zeroLength site + 2 + 7 * site.words))
        (execute (zeroCode site) a) (execute (zeroCode site) b) := by
  obtain ⟨ev, left, right, ia, ib, length⟩ := profile_paired_zero_linked fast site a b cursor.pcA cursor.pcB
    cursor.imageA cursor.imageB entryA entryB cursor.liveA cursor.liveB cursor.stack cursor.output ga gb
  have x := zero_replay_frame site a cursor.liveA
  have y := zero_replay_frame site b cursor.liveB
  refine ⟨ev, left, right, length.trans ?_, ?_, ?_, ia, ib,
    zero_replay_live site a cursor.liveA, zero_replay_live site b cursor.liveB,
    x.1.trans (cursor.stack.trans y.1.symm), x.2.trans (cursor.output.trans y.2.symm)⟩
  · cases site <;> rfl
  · rw [zero_replay_pc site a cursor.liveA, cursor.pcA, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [zero_replay_pc site b cursor.liveB, cursor.pcB, BitVec.add_assoc, ← BitVec.ofNat_add]

def xLow (s : Cpu) := execute OneSite.infinityX.code s
def xWritten (s : Cpu) := execute (zeroCode .infinityX) (xLow s)
def yLow (s : Cpu) := execute OneSite.infinityY.code (xWritten s)
def infinityStored (s : Cpu) := execute (zeroCode .infinityYZ) (yLow s)

structure StorePermissions (rights : Authority) (s : Cpu) : Prop where
  x : DataGrants rights OneSite.infinityX.code s
  xHigh : DataGrants rights (zeroCode .infinityX) (xLow s)
  y : DataGrants rights OneSite.infinityY.code (xWritten s)
  yz : DataGrants rights (zeroCode .infinityYZ) (yLow s)

theorem profile_paired_infinity_stores (cursor : StoreCursor fast base 0x88 a b)
    (entryA : CodeAuthority (instructions fast) base rightsA) (entryB : CodeAuthority (instructions fast) base rightsB)
    (ga : StorePermissions rightsA a) (gb : StorePermissions rightsB b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (infinityStored a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (infinityStored b) ∧
      events.length = 80 ∧ StoreCursor fast base 0x1b1 (infinityStored a) (infinityStored b) := by
  obtain ⟨e, l, r, n, c⟩ := StoreCursor.one .infinityX cursor entryA entryB ga.x gb.x
  obtain ⟨f, m, s, o, d⟩ := StoreCursor.zero .infinityX c entryA entryB ga.xHigh gb.xHigh
  obtain ⟨g, p, t, q, h⟩ := StoreCursor.one .infinityY d entryA entryB ga.y gb.y
  obtain ⟨i, u, v, w, j⟩ := StoreCursor.zero .infinityYZ h entryA entryB ga.yz gb.yz
  exact ⟨e ++ f ++ g ++ i, ((l.append m).append p).append u, ((r.append s).append t).append v,
    by simp only [List.length_append, n, o, q, w]; rfl, j⟩

#print axioms StoreCursor.one
#print axioms StoreCursor.zero
#print axioms profile_paired_infinity_stores

end Crypto.BlsG2Uncompress.X86_64
