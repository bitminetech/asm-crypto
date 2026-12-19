import Proofs.BlsMillerLoop.X86Move

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 800000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)

def moving (sq : Bool) (s : X86.Cpu) (n : Nat) : X86.Cpu :=
  Nat.rec (X86.step clear s) (fun _ prev => cycle sq prev) n

theorem moving_succ (sq : Bool) (s : X86.Cpu) (n : Nat) :
    moving sq s (n+1) = cycle sq (moving sq s n) := rfl

theorem moving_zero (sq : Bool) (s : X86.Cpu) : moving sq s 0 = X86.step clear s := rfl

attribute [local irreducible] moving

structure Progress (b : Buffers) (sq : Bool) (s u : X86.Cpu) (n : Nat) : Prop where
  kept : Carried s u
  mem : memory u = moved b sq (memory s) n
  index : u.regs.get .rax = BitVec.ofNat 64 (8 * n)
  stack : u.regs.get .rsp = s.regs.get .rsp
  live : u.ms = none
  pc : u.rip = if n = 72 then s.rip + (if sq then 23#64 else 26#64) else s.rip + 2#64

variable {b : Buffers} {s : X86.Cpu}

theorem progress (v : b.Valid) (a : Pointers b s) (sq : Bool)
    (live : s.ms = none) (safe : canonical (s.rip + 2#64) = true)
    (n : Nat) (bound : n ≤ 72) : Progress b sq s (moving sq s n) n := by
  induction n with
  | zero =>
    rw [moving_zero]
    obtain ⟨idx,pc,mem,sp,ok,keep⟩ := set_copy s live
    exact ⟨keep,congrArg Crypto.X86_64.byteView mem,idx,sp,ok,pc⟩
  | succ i ih =>
    have hi : i < 72 := by omega
    let u := moving sq s i
    have h : Progress b sq s u i := ih (by omega)
    have atPC : u.rip = s.rip + 2#64 := by rw [h.pc,if_neg (by omega)]
    rw [moving_succ]
    have ptr : Pointers b u := ⟨h.kept.rbx.trans a.acc,h.kept.r13.trans a.work⟩
    have can : canonical u.rip = true := atPC.symm ▸ safe
    obtain ⟨mem,pc,idx,sp,ok,keep⟩ := move_word sq ⟨i,hi⟩ h.live ptr h.index can
    refine ⟨h.kept.trans keep,?_,idx,sp.trans h.stack,ok,?_⟩
    · rw [mem,h.mem]
      exact moved_step v (memory s) sq i hi
    · rw [pc,atPC]
      cases sq <;> by_cases last : i+1 = 72 <;> simp [last,BitVec.add_assoc]

theorem Progress.done {sq : Bool} {t : X86.Cpu} (h : Progress b sq s t 72) (v : b.Valid) :
    CopyBack b (b.src sq) (memory s) (memory t) ∧ Carried s t ∧
      t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.rip = s.rip + (if sq then 23#64 else 26#64) := by
  refine ⟨moved_complete v h.mem,h.kept,h.stack,h.live,?_⟩
  rw [h.pc,if_pos rfl]

theorem copied (v : b.Valid) (a : Pointers b s) (sq : Bool)
    (live : s.ms = none) (safe : canonical (s.rip + 2#64) = true) :
    let t := moving sq s 72
    CopyBack b (b.src sq) (memory s) (memory t) ∧ Carried s t ∧
      t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.rip = s.rip + (if sq then 23#64 else 26#64) := by
  have h := progress v a sq live safe 72 (by decide)
  exact h.done v

#print axioms moving_succ
#print axioms moving_zero
#print axioms progress
#print axioms Progress.done
#print axioms copied

end Crypto.BlsMillerLoop.X86_64
