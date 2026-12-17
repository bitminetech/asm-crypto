import Proofs.BlsG2Uncompress.X86ProfileTail
import Proofs.BlsG2Uncompress.X86InfinityValues

set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsG2Double (readPoint)

variable {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu}

structure TailEntry (fast : Bool) (base : Val) (ra rb : Authority) (a b : Cpu) : Prop where
  cursor : ProfileInfinityCursor fast base ra rb 0x1b a b
  ea : CodeAuthority (instructions fast) base ra
  eb : CodeAuthority (instructions fast) base rb
  invalid : X86.canonical (base + 0x5c3#64) = true
  finite : X86.canonical (base + 0x1b6#64) = true
  stack : a.regs.get .rsp = b.regs.get .rsp
  output : a.regs.get .rbp = b.regs.get .rbp
  headA : (inputBytes a)[0] = 0xc0
  headB : (inputBytes b)[0] = 0xc0

theorem infinity_reference {s : Cpu} (head : (inputBytes s)[0] = 0xc0) :
    reference (inputBytes s) = if tailOK s then some infinityPoint else none := by
  rw [dispatch_eq (inputBytes s) 0xc0#8 head]
  change dispatch 0xc0#8 (tailOK s) _ = _
  cases tailOK s <;> rfl

def acceptsInfinity (s : Cpu) := infinityReturned (infinityAfterTail s)
def rejectsTail (s : Cpu) := execute (ReturnLane false) (infinityAfterTail s)

structure AcceptedInfinity (s t : Cpu) : Prop where
  result : reference (inputBytes s) = some (readPoint (byteView t.mem) (s.regs.get .rbp))
  status : t.regs.get .rax = 0#64
  stack : t.regs.get .rsp = s.regs.get .rsp + 408#64 + 48#64 + 8#64
  live : t.ms = none
  restored : Restored (s.regs.get .rsp) t

theorem accept_effect {s v : Cpu} (head : (inputBytes s)[0] = 0xc0) (ok : tailOK s = true)
    (tail : TailFacts s v) (stored : Stored base v (infinityStored v))
    (target : X86.canonical (base + 0x5ac#64) = true)
    (result : ExitFacts true (infinityJumped v) (infinityReturned v))
    (mem : (infinityReturned v).mem = (infinityStored v).mem) :
    AcceptedInfinity s (infinityReturned v) := by
  refine ⟨?_, result.status, ?_, result.live, ?_⟩
  · rw [infinity_reference head, if_pos ok, mem, ← tail.output, stored.point]
  · have keep : (infinityJumped v).regs.get .rsp = (infinityStored v).regs.get .rsp := by
      rw [infinityJumped, jump_effect_at _ stored.pc stored.live target]
    rw [result.stack, keep, stored.stack, tail.stack]
  · have keep : (infinityJumped v).regs.get .rsp = (infinityStored v).regs.get .rsp := by
      rw [infinityJumped, jump_effect_at _ stored.pc stored.live target]
    rw [← tail.stack, ← stored.stack, ← keep]
    exact result.restored

theorem profile_paired_valid_infinity_scan_return (c : TailEntry fast base rightsA rightsB a b)
    (ok : tailOK a = true) (target : X86.canonical (base + 0x5ac#64) = true)
    (wa : StoreArea base rightsA (infinityAfterTail a)) (wb : StoreArea base rightsB (infinityAfterTail b))
    (ra : ReturnAccess rightsA (infinityJumped (infinityAfterTail a)))
    (rb : ReturnAccess rightsB (infinityJumped (infinityAfterTail b))) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (acceptsInfinity a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (acceptsInfinity b) ∧
      events.length = 114 ∧ AcceptedInfinity a (acceptsInfinity a) ∧ AcceptedInfinity b (acceptsInfinity b) := by
  obtain ⟨ev, x, y, n, z, ta, tb⟩ :=
    profile_paired_scan_and_tail c.cursor c.ea c.eb c.invalid c.finite c.stack c.output
  rw [ok] at z
  obtain ⟨ga, sa⟩ := store_effect wa z.pcA z.liveA
  obtain ⟨gb, sb⟩ := store_effect wb z.pcB z.liveB
  obtain ⟨e, p, q, m, u, v, ma, mb⟩ :=
    profile_paired_infinity_stores_return z c.ea c.eb target ⟨ga, ra⟩ ⟨gb, rb⟩
  have same : tailOK a = tailOK b := c.cursor.sameTail
  exact ⟨ev ++ e, x.append p, y.append q, (by rw [List.length_append, n, m]),
    accept_effect c.headA ok ta sa target u ma, accept_effect c.headB (same.symm.trans ok) tb sb target v mb⟩

structure Rejected (s t : Cpu) : Prop where
  result : reference (inputBytes s) = none
  status : t.regs.get .rax = 10#64
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp + 408#64 + 48#64 + 8#64
  live : t.ms = none
  restored : Restored (s.regs.get .rsp) t

theorem reject_effect {s v t : Cpu} (ref : reference (inputBytes s) = none) (tail : TailFacts s v)
    (result : ExitFacts false v t) : Rejected s t :=
  ⟨ref, result.status, result.memory.trans tail.memory, by rw [result.stack, tail.stack], result.live,
    by rw [← tail.stack]; exact result.restored⟩

theorem profile_paired_invalid_scan_return (c : TailEntry fast base rightsA rightsB a b)
    (bad : tailOK a = false)
    (ra : ReturnAccess rightsA (infinityAfterTail a)) (rb : ReturnAccess rightsB (infinityAfterTail b)) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (rejectsTail a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (rejectsTail b) ∧
      events.length = 33 ∧ Rejected a (rejectsTail a) ∧ Rejected b (rejectsTail b) := by
  obtain ⟨ev, x, y, n, z, ta, tb⟩ :=
    profile_paired_scan_and_tail c.cursor c.ea c.eb c.invalid c.finite c.stack c.output
  rw [bad] at z
  obtain ⟨e, p, q, m, u, v⟩ := StoreCursor.finish false z c.ea c.eb ra rb
  have same : tailOK a = tailOK b := c.cursor.sameTail
  have failA : reference (inputBytes a) = none := by rw [infinity_reference c.headA, bad]; rfl
  have failB : reference (inputBytes b) = none := by rw [infinity_reference c.headB, ← same, bad]; rfl
  exact ⟨ev ++ e, x.append p, y.append q, (by rw [List.length_append, n, m]),
    reject_effect failA ta u, reject_effect failB tb v⟩

#print axioms infinity_reference
#print axioms accept_effect
#print axioms profile_paired_valid_infinity_scan_return
#print axioms reject_effect
#print axioms profile_paired_invalid_scan_return

end Crypto.BlsG2Uncompress.X86_64
