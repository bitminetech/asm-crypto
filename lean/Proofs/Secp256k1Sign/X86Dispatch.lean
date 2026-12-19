import Proofs.Secp256k1Sign.X86Success

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Secp256k1.PublicKey (orderWords)
open Crypto.X86_64 (byteView)
open ECDH.X86_64 (parentTrace trace_append)

set_option maxRecDepth 22000
set_option maxHeartbeats 3800000

def dispatch (a : Slots) :=
  if a.full then
    if a.x.toNat < order then (exhaustion ++ recovery) ++ success else exhaustion ++ recovery
  else exhaustion

def savedX (s : Cpu) := readLimbs s.mem (s.regs.get .rsp + 128#64)
def savedS (s : Cpu) := readLimbs s.mem (slot s)
def checked (s : Cpu) := runOps exhaustion s
def recovered (s : Cpu) := runOps recovery (checked s)

structure AtExit (a : Slots) (s : Cpu) : Prop where
  bounded : a.Bounded
  selected : s.regs.get .r12 = bit64 a.full
  x : (savedX s).value = a.x.toNat
  y : (savedS s).value = a.s.toNat
  writes : CanWrite s
  target : canonical (s.rip + 261#64) = true

structure Done (a : Slots) (s t : Cpu) : Prop where
  result : Delivered (byteView s.mem) (byteView t.mem) (s.regs.get .r14) (t.regs.get .rax) (Sign.finish a.value)
  pc : t.rip = s.rip + 261#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none

structure Checked (a : Slots) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 14#64
  memory : t.mem = s.mem
  sp : t.regs.get .rsp = s.regs.get .rsp
  pool : t.regs.get .r15 = s.regs.get .r15
  out : t.regs.get .r14 = s.regs.get .r14
  value : (savedX t).value = a.x.toNat
  writes : CanWrite t
  target : canonical (t.rip + 247#64) = true

structure Recovered (a : Slots) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + if a.x.toNat < order then 84#64 else 261#64
  memory : t.mem = s.mem
  sp : t.regs.get .rsp = s.regs.get .rsp
  pool : t.regs.get .r15 = s.regs.get .r15
  out : t.regs.get .r14 = s.regs.get .r14
  status : t.regs.get .rax = 23
  words : limbs t = savedX s
  writes : CanWrite t

attribute [local irreducible] runOps parentTrace

private theorem can_write {s t : Cpu} (h : CanWrite s) (live : t.ms = none) (mem : t.mem = s.mem)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (pool : t.regs.get .r15 = s.regs.get .r15)
    (out : t.regs.get .r14 = s.regs.get .r14) : CanWrite t := by
  refine ⟨live,?_,?_,?_⟩
  · simp only [modulusWordsAt,mem,pool]; exact h.table
  · rw [slot,sp,out]; exact h.stack
  · rw [pool,out]; exact h.pool

theorem check_exit {s : Cpu} {a : Slots} (h : AtExit a s) (full : a.full = true) :
    Checked a s (checked s) := by
  have g : Terminal s (checked s) 22 (if a.full then 14#64 else 261#64) :=
    exhaustion_effect s a.full h.selected h.writes.live h.target
  have pc := g.pc
  rw [if_pos full] at pc
  have sp := g.saved .rsp (by decide)
  have pool := g.saved .r15 (by decide)
  have out := g.saved .r14 (by decide)
  refine ⟨pc,g.memory,sp,pool,out,?_,can_write h.writes g.live g.memory sp pool out,?_⟩
  · rw [savedX,g.memory,sp]; exact h.x
  · rw [pc,BitVec.add_assoc]; exact h.target

theorem recover_exit {s : Cpu} {a : Slots} (h : AtExit a s) (full : a.full = true) :
    Recovered a s (recovered s) := by
  have g := check_exit h full
  have u : Recovery (checked s) (recovered s) := recovery_effect _ g.writes.live g.writes.table g.target
  have keep (r : GPR) (which : r = .rsp ∨ r = .r14 ∨ r = .r15) :
      (recovered s).regs.get r = s.regs.get r := by
    rcases which with rfl | rfl | rfl <;> simp (config := {decide := true}) [u.saved,g.sp,g.pool,g.out]
  have sp := keep .rsp (Or.inl rfl)
  have out := keep .r14 (Or.inr (Or.inl rfl))
  have pool := keep .r15 (Or.inr (Or.inr rfl))
  have mem := u.memory.trans g.memory
  refine ⟨?_,mem,sp,pool,out,u.status,?_,can_write h.writes u.live mem sp pool out⟩
  · rw [u.pc,g.pc]
    change s.rip + 14#64 + (if (savedX (checked s)).value < order then 70#64 else 247#64) = _
    rw [g.value]
    split <;> simp [BitVec.add_assoc]
  · rw [u.words,g.memory,g.sp]; rfl

theorem dispatch_effect {a : Slots} {s : Cpu} (h : AtExit a s) :
    Done a s (runOps (dispatch a) s) := by
  unfold dispatch
  by_cases full : a.full = true
  · rw [if_pos full]
    have u := recover_exit h full
    by_cases lt : a.x.toNat < order
    · rw [if_pos lt,execute_append,execute_append]
      change Done a s (runOps success (recovered s))
      have z := success_effect _ u.writes
      refine ⟨?_,?_,z.stack.trans u.sp,z.live⟩
      · rw [z.status]
        have w := z.output
        rw [u.memory,u.out,u.words,slot,u.sp] at w
        exact publication a h.bounded h.x h.y full (by rw [h.x]; exact lt) w
      · rw [z.pc,u.pc,if_pos lt]; simp [BitVec.add_assoc]
    · rw [if_neg lt,execute_append]
      change Done a s (recovered s)
      refine ⟨?_,by rw [u.pc,if_neg lt],u.sp,u.writes.live⟩
      rw [u.status,u.memory]
      have no := no_publication (m := byteView s.mem) (p := s.regs.get .r14) _ _ a h.bounded h.x h.y
        (by intro _; rw [h.x]; exact lt)
      rw [if_pos full] at no
      exact no
  · rw [if_neg full]
    have g := exhaustion_effect s a.full h.selected h.writes.live h.target
    refine ⟨?_,by rw [g.pc,if_neg full],g.saved _ (by decide),g.live⟩
    rw [g.status,g.memory]
    have no := no_publication (m := byteView s.mem) (p := s.regs.get .r14) _ _ a h.bounded h.x h.y
      (fun h => False.elim (full h))
    rw [if_neg full] at no
    exact no

theorem dispatch_public {a b : Slots} {s t : Cpu} (hs : AtExit a s) (ht : AtExit b t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (pool : s.regs.get .r15 = t.regs.get .r15) (out : s.regs.get .r14 = t.regs.get .r14)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    dispatch a = dispatch b ∧ parentTrace (dispatch a) s = parentTrace (dispatch b) t := by
  obtain ⟨flags,test⟩ := exit_public a b hs.bounded ht.bounded same
  have e := exhaustion_public pc hs.writes.live ht.writes.live
  by_cases full : a.full = true
  · have other := flags.symm.trans full
    have u := check_exit hs full
    have v := check_exit ht other
    have r := (recovery_public (by rw [u.pc,v.pc,pc]) (by rw [u.sp,v.sp,sp])
      (by rw [u.pool,v.pool,pool]) u.writes.live v.writes.live u.writes.table v.writes.table u.target
      (show (savedX (checked s)).value < order ↔ (savedX (checked t)).value < order by
        rw [u.value,v.value]; exact test full)).1
    have f := recover_exit hs full
    have g := recover_exit ht other
    have z := success_public (by rw [f.pc,g.pc]; simp only [pc,test full])
      (by rw [f.sp,g.sp,sp]) (by rw [f.pool,g.pool,pool]) (by rw [f.out,g.out,out]) f.writes g.writes
    simp only [recovered,checked] at r z
    simp only [dispatch,full,other,if_true,test full]
    split <;> simp only [trace_append,execute_append,e,r,z,and_self]
  · have other : b.full ≠ true := fun h => full (flags.trans h)
    simp only [dispatch,if_neg full,if_neg other,e,and_self]

end Crypto.Secp256k1.Sign.X86_64
