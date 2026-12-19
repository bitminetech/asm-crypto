import Proofs.P256Sign.RISCVSuccess

namespace Crypto.P256.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.P256.PublicKey (orderWords)

set_option maxRecDepth 22000
set_option maxHeartbeats 3800000

def dispatch (a : Slots) :=
  if a.full then
    (exhaustion ++ recovery) ++ success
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
  table : wordsAt s (s.reg 25) = orderWords
  stack : Clear (slot s) (s.reg 19)

structure Done (a : Slots) (s t : CPU) : Prop where
  result : Delivered (s.mem) (t.mem) (s.reg 19) (t.reg 10) (Sign.finish a.value)
  pc : t.pc = s.pc + 426#64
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
  pc : t.pc = s.pc + 148#64
  memory : t.mem = s.mem
  sp : t.reg 2 = s.reg 2
  pool : t.reg 25 = s.reg 25
  out : t.reg 19 = s.reg 19
  words : scalarWords t = reduceOrder (savedX s)
  writes : Clear (slot t) (t.reg 19)

attribute [local irreducible] runOps observations

theorem check_exit {s : CPU} {a : Slots} (h : AtExit a s) (full : a.full = true) :
    ExitCheck a s (checked s) := by
  have g : Terminal s (checked s) 22 (if a.full then 6#64 else 426#64) := exhaustion_effect s a.full h.selected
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
  have pool := u.pool.trans g.pool
  have mem := u.memory.trans g.memory
  refine ⟨?_,mem,sp,pool,out,?_,?_⟩
  · rw [u.pc,g.pc,BitVec.add_assoc]; rfl
  · rw [u.words,g.sp]; simp only [savedX,wordsAt,g.memory]
  · rw [slot,sp,out]; exact h.stack

theorem dispatch_effect {a : Slots} {s : CPU} (h : AtExit a s) :
    Done a s (runOps (dispatch a) s) := by
  unfold dispatch
  by_cases full : a.full = true
  · rw [if_pos full]
    have u := recover_exit h full
    rw [run_append,run_append]
    change Done a s (runOps success (recovered s))
    have z := success_effect _ u.writes
    refine ⟨?_,?_,z.stack.trans u.sp⟩
    · rw [z.status]
      have w := z.output
      have same (p : Addr) : wordsAt (recovered s) p = wordsAt s p := by simp only [wordsAt,u.memory]
      rw [u.memory,u.out,u.words,slot,u.sp,same] at w
      exact publication a h.bounded h.x h.y full w
    · rw [z.pc,u.pc,BitVec.add_assoc]; rfl
  · rw [if_neg full]
    have g := exhaustion_effect s a.full h.selected
    refine ⟨?_,by rw [g.pc,if_neg full],g.saved _ (by decide)⟩
    rw [g.status,g.memory]
    have no := no_publication (m := s.mem) (p := s.reg 19) _ _ a h.bounded h.x h.y
      (fun h => False.elim (full h))
    exact no

theorem dispatch_public {a b : Slots} {s t : CPU} (hs : AtExit a s) (ht : AtExit b t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (pool : s.reg 25 = t.reg 25) (out : s.reg 19 = t.reg 19)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    dispatch a = dispatch b ∧ observations (dispatch a) s = observations (dispatch b) t := by
  have flags := exit_public a b same
  have e := exhaustion_public pc
  by_cases full : a.full = true
  · have other := flags.symm.trans full
    have u := check_exit hs full
    have v := check_exit ht other
    have r := recovery_public (s := checked s) (t := checked t) (by rw [u.pc,v.pc,pc]) (by rw [u.sp,v.sp,sp])
      (by rw [u.pool,v.pool,pool])
    have f := recover_exit hs full
    have g := recover_exit ht other
    have z := success_public (s := recovered s) (t := recovered t) (by rw [f.pc,g.pc,pc])
      (by rw [f.sp,g.sp,sp]) (by rw [f.out,g.out,out])
    simp only [recovered,checked] at r z
    simp only [dispatch,full,other,if_true,observations_append,run_append,e,r,z,and_self]
  · have other : b.full ≠ true := fun h => full (flags.trans h)
    simp only [dispatch,if_neg full,if_neg other,e,and_self]

end Crypto.P256.Sign.RISCV64
