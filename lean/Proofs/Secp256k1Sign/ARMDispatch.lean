import Proofs.Secp256k1Sign.ARMSuccess

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open ECDH.ARM64 (run_append Reads)

set_option maxRecDepth 22000
set_option maxHeartbeats 3800000

def dispatch (a : Slots) :=
  if a.full then
    if a.x.toNat < order then (exhaustion ++ recovery) ++ success else exhaustion ++ recovery
  else exhaustion

def savedX (s : State) := readLimbs s.mem (s.sp + 128#64)
def savedS (s : State) := readLimbs s.mem (slot s)
def checked (s : State) := runDecoded exhaustion s
def recovered (s : State) := runDecoded recovery (checked s)

structure AtExit (a : Slots) (s : State) : Prop where
  bounded : a.Bounded
  selected : s.readReg64 .x23 = bit64 a.full
  x : (savedX s).value = a.x.toNat
  y : (savedS s).value = a.s.toNat
  writes : CanWrite s
  reads : Reads s.mem (s.sp + 128#64)

structure Done (a : Slots) (s t : State) : Prop where
  result : Delivered (s.mem) (t.mem) (s.readReg64 .x21) (t.readReg64 .x0) (Sign.finish a.value)
  pc : t.pc = s.pc + 176#64
  platform : t.readReg64 .x18 = s.readReg64 .x18
  stack : t.sp = s.sp
  live : t.status = .Running

structure ExitCheck (a : Slots) (s t : State) : Prop where
  pc : t.pc = s.pc + 8#64
  memory : t.mem = s.mem
  platform : t.readReg64 .x18 = s.readReg64 .x18
  sp : t.sp = s.sp
  pool : t.readReg64 .x26 = s.readReg64 .x26
  out : t.readReg64 .x21 = s.readReg64 .x21
  value : (savedX t).value = a.x.toNat
  writes : CanWrite t
  reads : Reads t.mem (t.sp + 128#64)

structure Recovered (a : Slots) (s t : State) : Prop where
  pc : t.pc = s.pc + if a.x.toNat < order then 52#64 else 176#64
  memory : t.mem = s.mem
  platform : t.readReg64 .x18 = s.readReg64 .x18
  sp : t.sp = s.sp
  pool : t.readReg64 .x26 = s.readReg64 .x26
  out : t.readReg64 .x21 = s.readReg64 .x21
  status : t.readReg64 .x0 = 23
  words : limbs t = savedX s
  writes : CanWrite t

attribute [local irreducible] runDecoded decodedEvents

private theorem can_write {s t : State} (h : CanWrite s) (live : t.status = s.status) (mem : t.mem = s.mem)
    (sp : t.sp = s.sp) (pool : t.readReg64 .x26 = s.readReg64 .x26)
    (out : t.readReg64 .x21 = s.readReg64 .x21) : CanWrite t := by
  have p : loadAt t = loadAt s := pool
  refine ⟨⟨live.trans h.ready.live,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [mem,p]; exact h.ready.readable
  · rw [mem,p]; exact h.ready.table
  · rw [mem,slot,sp]; exact h.reads
  · simp only [mem,target,out]; exact h.wr
  · simp only [mem,target,out]; exact h.ws
  · rw [slot,sp,out]; exact h.stack
  · rw [p,out]; exact h.pool

theorem check_exit {s : State} {a : Slots} (h : AtExit a s) (full : a.full = true) :
    ExitCheck a s (checked s) := by
  rw [checked,exhaustion_effect s a.full h.selected,if_pos full]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,h.x,can_write h.writes rfl rfl rfl rfl rfl,h.reads⟩

theorem recover_exit {s : State} {a : Slots} (h : AtExit a s) (full : a.full = true) :
    Recovered a s (recovered s) := by
  have g := check_exit h full
  have u : Recovery (checked s) (recovered s) := recovery_effect _ g.writes.ready g.reads
  have sp := u.stack.trans g.sp
  have out := (u.saved 21 (by decide) (by decide)).trans g.out
  have pool := (u.saved 26 (by decide) (by decide)).trans g.pool
  have platform := (u.saved 18 (by decide) (by decide)).trans g.platform
  have mem := u.memory.trans g.memory
  have live := (u.live.trans g.writes.ready.live).trans h.writes.ready.live.symm
  refine ⟨?_,mem,platform,sp,pool,out,u.status,?_,can_write h.writes live mem sp pool out⟩
  · rw [u.pc,g.pc]
    change s.pc + 8#64 + (if (savedX (checked s)).value < order then 44#64 else 168#64) = _
    rw [g.value]
    split <;> simp [BitVec.add_assoc]
  · rw [u.words,g.memory,g.sp]; rfl

theorem dispatch_effect {a : Slots} {s : State} (h : AtExit a s) :
    Done a s (runDecoded (dispatch a) s) := by
  unfold dispatch
  by_cases full : a.full = true
  · rw [if_pos full]
    have u := recover_exit h full
    by_cases lt : a.x.toNat < order
    · rw [if_pos lt,run_append,run_append]
      change Done a s (runDecoded success (recovered s))
      have z := success_effect _ u.writes
      refine ⟨?_,?_,z.platform.trans u.platform,z.stack.trans u.sp,z.live⟩
      · rw [z.status]
        have w := z.output
        rw [u.memory,u.out,u.words,slot,u.sp] at w
        exact publication a h.bounded h.x h.y full (by rw [h.x]; exact lt) w
      · rw [z.pc,u.pc,if_pos lt]; simp [BitVec.add_assoc]
    · rw [if_neg lt,run_append]
      change Done a s (recovered s)
      refine ⟨?_,by rw [u.pc,if_neg lt],u.platform,u.sp,u.writes.ready.live⟩
      rw [u.status,u.memory]
      have no := no_publication (m := s.mem) (p := s.readReg64 .x21) _ _ a h.bounded h.x h.y
        (by intro _; rw [h.x]; exact lt)
      rw [if_pos full] at no
      exact no
  · rw [if_neg full]
    rw [exhaustion_effect s a.full h.selected,if_neg full]
    refine ⟨?_,rfl,rfl,rfl,h.writes.ready.live⟩
    have no := no_publication (m := s.mem) (p := s.readReg64 .x21) _ _ a h.bounded h.x h.y
      (fun h => False.elim (full h))
    rw [if_neg full] at no
    exact no

theorem dispatch_public {a b : Slots} {s t : State} (hs : AtExit a s) (ht : AtExit b t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (pool : s.readReg64 .x26 = t.readReg64 .x26) (out : s.readReg64 .x21 = t.readReg64 .x21)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    dispatch a = dispatch b ∧ decodedEvents (dispatch a) s = decodedEvents (dispatch b) t := by
  obtain ⟨flags,test⟩ := exit_public a b hs.bounded ht.bounded same
  have e := exhaustion_public pc sp (hs.selected.trans ((congrArg bit64 flags).trans ht.selected.symm))
  by_cases full : a.full = true
  · have other := flags.symm.trans full
    have u := check_exit hs full
    have v := check_exit ht other
    have pub : PublicRegisters [26] (checked s) (checked t) := by
      refine ⟨by rw [u.pc,v.pc,pc],by rw [u.sp,v.sp,sp],?_⟩
      intro j hj
      rw [List.mem_singleton] at hj
      subst j
      exact u.pool.trans (pool.trans v.pool.symm)
    have r := (recovery_public pub u.writes.ready v.writes.ready u.reads v.reads
      (show (savedX (checked s)).value < order ↔ (savedX (checked t)).value < order by
        rw [u.value,v.value]; exact test full)).1
    have f := recover_exit hs full
    have g := recover_exit ht other
    have z := success_public (by rw [f.pc,g.pc]; simp only [pc,test full])
      (by rw [f.sp,g.sp,sp]) (by rw [loadAt,loadAt,f.pool,g.pool,pool]) (by rw [f.out,g.out,out]) f.writes g.writes
    simp only [recovered,checked] at r z
    simp only [dispatch,full,other,if_true,test full]
    split <;> simp only [decodedEvents_append,run_append,e,r,z,and_self]
  · have other : b.full ≠ true := fun h => full (flags.trans h)
    simp only [dispatch,if_neg full,if_neg other,e,and_self]

end Crypto.Secp256k1.Sign.ARM64
