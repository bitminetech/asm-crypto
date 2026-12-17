import Proofs.BlsG2Uncompress.X86ProfileInfinityStores

set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

variable {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu}

structure ReturnAccess (rights : Authority) (s : Cpu) : Prop where
  target : X86.canonical (s.mem.readSize .q (s.regs.get .rsp + 408#64 + 48#64)) = true
  reads : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
    ⟨false, s.regs.get .rsp + 408#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      X86.canonical p = true ∧ rights.readable p

structure Restored (sp : Val) (t : Cpu) : Prop where
  pc : t.rip = t.mem.readSize .q (sp + 408#64 + 48#64)
  saved : ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
    t.mem.readSize .q (sp + 408#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

theorem return_restored (ok : Bool) (s : Cpu) (live : s.ms = none)
    (target : X86.canonical (s.mem.readSize .q (s.regs.get .rsp + 408#64 + 48#64)) = true) :
    Restored (s.regs.get .rsp) (execute (ReturnLane ok) s) := by
  obtain ⟨_, _, pc, memory, _⟩ := return_effect ok s live target
  constructor
  · rw [memory, pc]
  · intro i
    rw [memory, return_saved ok s live target]

structure ExitFacts (ok : Bool) (s t : Cpu) : Prop where
  status : t.regs.get .rax = if ok then 0#64 else 10#64
  stack : t.regs.get .rsp = s.regs.get .rsp + 408#64 + 48#64 + 8#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp + 408#64 + 48#64)
  memory : t.mem = s.mem
  live : t.ms = none
  restored : Restored (s.regs.get .rsp) t

theorem StoreCursor.finish (ok : Bool) (c : StoreCursor fast base (returnOffset ok) a b)
    (ea : CodeAuthority (instructions fast) base rightsA) (eb : CodeAuthority (instructions fast) base rightsB)
    (ra : ReturnAccess rightsA a) (rb : ReturnAccess rightsB b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute (ReturnLane ok) a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute (ReturnLane ok) b) ∧
      events.length = 9 ∧ ExitFacts ok a (execute (ReturnLane ok) a) ∧ ExitFacts ok b (execute (ReturnLane ok) b) := by
  obtain ⟨ev, x, y, n⟩ := profile_return_paired fast ok a b c.pcA c.pcB c.imageA c.imageB ea eb
    c.liveA c.liveB ra.target rb.target c.stack
    (return_grants _ _ _ c.liveA ra.reads) (return_grants _ _ _ c.liveB rb.reads)
  obtain ⟨sa, ua, pa, ma, la⟩ := return_effect ok a c.liveA ra.target
  obtain ⟨sb, ub, pb, mb, lb⟩ := return_effect ok b c.liveB rb.target
  exact ⟨ev, x, y, n, ⟨sa, ua, pa, ma, la, return_restored ok a c.liveA ra.target⟩,
    ⟨sb, ub, pb, mb, lb, return_restored ok b c.liveB rb.target⟩⟩

theorem jump_effect_at (s : Cpu) (pc : s.rip = base + 0x1b1#64) (live : s.ms = none)
    (target : X86.canonical (base + 0x5ac#64) = true) :
    step infinityJump s = {s with rip := base + 0x5ac#64} := by
  have addr : s.rip + 5#64 + 0x3f6#64 = base + 0x5ac#64 := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [infinity_jump_effect s live (addr.symm ▸ target : X86.canonical (s.rip + 5#64 + 0x3f6#64) = true), addr]

theorem StoreCursor.jump (c : StoreCursor fast base 0x1b1 a b)
    (ea : CodeAuthority (instructions fast) base rightsA) (eb : CodeAuthority (instructions fast) base rightsB)
    (target : X86.canonical (base + 0x5ac#64) = true) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (step infinityJump a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (step infinityJump b) ∧ events.length = 1 ∧
      StoreCursor fast base (returnOffset true) (step infinityJump a) (step infinityJump b) := by
  obtain ⟨ev, x, y, pa, pb, n⟩ := profile_paired_infinity_jump fast a b c.pcA c.pcB c.imageA c.imageB ea eb
    c.liveA c.liveB target
  refine ⟨ev, x, y, n, pa, pb, x.keeps_code ⟨ea.code, ea.separate⟩ c.imageA,
    y.keeps_code ⟨eb.code, eb.separate⟩ c.imageB, ?_, ?_, ?_, ?_⟩
  · rw [jump_effect_at _ c.pcA c.liveA target]; exact c.liveA
  · rw [jump_effect_at _ c.pcB c.liveB target]; exact c.liveB
  · rw [jump_effect_at _ c.pcA c.liveA target, jump_effect_at _ c.pcB c.liveB target]; exact c.stack
  · rw [jump_effect_at _ c.pcA c.liveA target, jump_effect_at _ c.pcB c.liveB target]; exact c.output

def infinityJumped (s : Cpu) := step infinityJump (infinityStored s)
def infinityReturned (s : Cpu) := execute (ReturnLane true) (infinityJumped s)

structure InfinityAccess (rights : Authority) (s : Cpu) : Prop where
  stores : StorePermissions rights s
  restore : ReturnAccess rights (infinityJumped s)

theorem profile_paired_infinity_stores_return (c : StoreCursor fast base 0x88 a b)
    (ea : CodeAuthority (instructions fast) base rightsA) (eb : CodeAuthority (instructions fast) base rightsB)
    (target : X86.canonical (base + 0x5ac#64) = true)
    (ga : InfinityAccess rightsA a) (gb : InfinityAccess rightsB b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (infinityReturned a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (infinityReturned b) ∧
      events.length = 90 ∧ ExitFacts true (infinityJumped a) (infinityReturned a) ∧
      ExitFacts true (infinityJumped b) (infinityReturned b) ∧
      (infinityReturned a).mem = (infinityStored a).mem ∧ (infinityReturned b).mem = (infinityStored b).mem := by
  obtain ⟨e, x, y, m, j⟩ := profile_paired_infinity_stores c ea eb ga.stores gb.stores
  obtain ⟨f, u, v, n, r⟩ := j.jump ea eb target
  obtain ⟨g, p, q, l, sa, sb⟩ := r.finish true ea eb ga.restore gb.restore
  refine ⟨e ++ f ++ g, (x.append u).append p, (y.append v).append q,
    by simp only [List.length_append, m, n, l], sa, sb, sa.memory.trans ?_, sb.memory.trans ?_⟩
  · rw [jump_effect_at _ j.pcA j.liveA target]
  · rw [jump_effect_at _ j.pcB j.liveB target]

#print axioms return_restored
#print axioms StoreCursor.finish
#print axioms jump_effect_at
#print axioms StoreCursor.jump
#print axioms profile_paired_infinity_stores_return

end Crypto.BlsG2Uncompress.X86_64
