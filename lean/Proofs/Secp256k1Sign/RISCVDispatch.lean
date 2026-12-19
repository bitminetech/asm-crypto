import Proofs.Secp256k1Sign.RISCVSuccess

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.Secp256k1.PublicKey (orderWords)

set_option maxRecDepth 22000
set_option maxHeartbeats 3800000

def dispatch (a : Slots) :=
  if a.full then
    if a.x.toNat < order then (exhaustion ++ recovery) ++ success else exhaustion ++ recovery
  else exhaustion

def savedX (s : CPU) := wordsAt s (s.reg 2 + 128#64)
def savedS (s : CPU) := wordsAt s (slot s)
def checked (s : CPU) := runOps exhaustion s
def recovered (s : CPU) := runOps recovery (checked s)

structure AtExit (a : Slots) (s : CPU) : Prop where
  bounded : a.Bounded
  selected : s.reg 20 = bit64 a.full
  x : (savedX s).value = a.x.toNat
  y : (savedS s).value = a.s.toNat
  reverse : Separate s
  table : wordsAt s (s.reg 25) = orderWords
  literal : wordsAt s (s.pc + 0x1c6c#64) = halfOrder
  stack : Clear (slot s) (s.reg 19)
  pool : Clear (s.reg 25) (s.reg 19)
  half : Clear (s.pc + 0x1c6c#64) (s.reg 19)

structure Done (a : Slots) (s t : CPU) : Prop where
  result : Delivered (s.mem) (t.mem) (s.reg 19) (t.reg 10) (Sign.finish a.value)
  pc : t.pc = s.pc + 656#64
  stack : t.reg 2 = s.reg 2

structure ExitCheck (a : Slots) (s t : CPU) : Prop where
  pc : t.pc = s.pc + 6#64
  memory : t.mem = s.mem
  sp : t.reg 2 = s.reg 2
  pool : t.reg 25 = s.reg 25
  out : t.reg 19 = s.reg 19
  value : (savedX t).value = a.x.toNat
  table : wordsAt t (t.reg 25) = orderWords

structure Recovered (a : Slots) (s t : CPU) : Prop where
  pc : t.pc = s.pc + if a.x.toNat < order then 88#64 else 656#64
  memory : t.mem = s.mem
  sp : t.reg 2 = s.reg 2
  pool : t.reg 25 = s.reg 25
  out : t.reg 19 = s.reg 19
  status : t.reg 10 = 23
  words : scalarWords t = savedX s
  writes : a.x.toNat < order → CanWrite t

attribute [local irreducible] runOps observations

theorem check_exit {s : CPU} {a : Slots} (h : AtExit a s) (full : a.full = true) :
    ExitCheck a s (checked s) := by
  have g : Terminal s (checked s) 22 (if a.full then 6#64 else 656#64) := exhaustion_effect s a.full h.selected
  have pc := g.pc
  rw [if_pos full] at pc
  have sp := g.saved 2 (by decide)
  have pool := g.saved 25 (by decide)
  have out := g.saved 19 (by decide)
  refine ⟨pc,g.memory,sp,pool,out,?_,?_⟩
  · rw [savedX,sp]; simp only [wordsAt,g.memory]; exact h.x
  · rw [pool]; simp only [wordsAt,g.memory]; exact h.table

theorem recover_exit {s : CPU} {a : Slots} (h : AtExit a s) (full : a.full = true) :
    Recovered a s (recovered s) := by
  have g := check_exit h full
  have u : Recovery (checked s) (recovered s) := recovery_effect _ g.table
  have sp := u.stack.trans g.sp
  have out := u.output.trans g.out
  have pool := u.table.trans g.pool
  have mem := u.memory.trans g.memory
  have pc : (recovered s).pc = s.pc + if a.x.toNat < order then 88#64 else 656#64 := by
    rw [u.pc,g.pc]
    change s.pc + 6#64 + (if (savedX (checked s)).value < order then 82#64 else 650#64) = _
    rw [g.value]
    split <;> simp [BitVec.add_assoc]
  refine ⟨pc,mem,sp,pool,out,u.status,?_,?_⟩
  · rw [u.words,g.sp]; simp only [wordsAt,g.memory]; rfl
  · intro lt
    have addr : halfAt (recovered s) = s.pc + 0x1c6c#64 := by
      rw [halfAt,pc,if_pos lt,BitVec.add_assoc]; rfl
    have same (p : Addr) : wordsAt (recovered s) p = wordsAt s p := by simp only [wordsAt,mem]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [Separate,sp,out]; exact h.reverse
    · rw [pool,same,h.table]
    · rw [addr,same,h.literal]
    · rw [slot,sp,out]; exact h.stack
    · rw [pool,out]; exact h.pool
    · rw [addr,out]; exact h.half
    · rw [slot,sp,same]; exact h.y.symm ▸ (h.bounded full).2

theorem dispatch_effect {a : Slots} {s : CPU} (h : AtExit a s) :
    Done a s (runOps (dispatch a) s) := by
  unfold dispatch
  by_cases full : a.full = true
  · rw [if_pos full]
    have u := recover_exit h full
    by_cases lt : a.x.toNat < order
    · rw [if_pos lt,run_append,run_append]
      change Done a s (runOps success (recovered s))
      have z := success_effect _ (u.writes lt)
      refine ⟨?_,?_,z.stack.trans u.sp⟩
      · rw [z.status]
        have w := z.output
        have same (p : Addr) : wordsAt (recovered s) p = wordsAt s p := by simp only [wordsAt,u.memory]
        rw [u.memory,u.out,savedR,slot,u.sp,same,same] at w
        exact publication a h.bounded h.x h.y full (by rw [h.x]; exact lt) w
      · rw [z.pc,u.pc,if_pos lt]; simp [BitVec.add_assoc]
    · rw [if_neg lt,run_append]
      change Done a s (recovered s)
      refine ⟨?_,by rw [u.pc,if_neg lt],u.sp⟩
      rw [u.status,u.memory]
      have no := no_publication (m := s.mem) (p := s.reg 19) _ _ a h.bounded h.x h.y
        (by intro _; rw [h.x]; exact lt)
      rw [if_pos full] at no
      exact no
  · rw [if_neg full]
    have g := exhaustion_effect s a.full h.selected
    refine ⟨?_,by rw [g.pc,if_neg full],g.saved _ (by decide)⟩
    rw [g.status,g.memory]
    have no := no_publication (m := s.mem) (p := s.reg 19) _ _ a h.bounded h.x h.y
      (fun h => False.elim (full h))
    rw [if_neg full] at no
    exact no

theorem dispatch_public {a b : Slots} {s t : CPU} (hs : AtExit a s) (ht : AtExit b t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (pool : s.reg 25 = t.reg 25) (out : s.reg 19 = t.reg 19)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    dispatch a = dispatch b ∧ observations (dispatch a) s = observations (dispatch b) t := by
  obtain ⟨flags,test⟩ := exit_public a b hs.bounded ht.bounded same
  have e := (exhaustion_public pc).1
  by_cases full : a.full = true
  · have other := flags.symm.trans full
    have u := check_exit hs full
    have v := check_exit ht other
    have r := (recovery_public (by rw [u.pc,v.pc,pc]) (by rw [u.sp,v.sp,sp])
      (by rw [u.pool,v.pool,pool]) u.table v.table
      (show (savedX (checked s)).value < order ↔ (savedX (checked t)).value < order by
        rw [u.value,v.value]; exact test full)).1
    have f := recover_exit hs full
    have g := recover_exit ht other
    simp only [dispatch,full,other,if_true,test full]
    simp only [checked] at r
    split
    · next lt =>
      have z := success_public (by rw [f.pc,g.pc]; simp only [pc,test full])
        (by rw [f.sp,g.sp,sp]) (by rw [f.pool,g.pool,pool]) (by rw [f.out,g.out,out])
        (f.writes ((test full).mpr lt)) (g.writes lt)
      simp only [recovered,checked] at z
      simp only [observations_append,run_append,e,r,z,and_self]
    · simp only [observations_append,e,r,and_self]
  · have other : b.full ≠ true := fun h => full (flags.trans h)
    simp only [dispatch,if_neg full,if_neg other,e,and_self]

end Crypto.Secp256k1.Sign.RISCV64
