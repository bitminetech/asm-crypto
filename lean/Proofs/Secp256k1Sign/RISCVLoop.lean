import Proofs.Secp256k1Sign.RISCVCountdown

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps observations advance

theorem control_chain {s u t : CPU}
    (h : Stable s.mem u.mem (s.reg 2) 992) (held : Held s u)
    (g : Stable u.mem t.mem (u.reg 2) 992) :
    Stable s.mem t.mem (s.reg 2) 992 := by
  rw [held.stack] at g
  exact h.trans g

inductive RoundPath (base : BitVec 64) (s : CPU) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {u w t first middle last}
      (candidate : Trial base s d e (n+1) st z first u)
      (refresh : RetryPath base u d e (n+1) (nonceNext st).2 (z.merge (draw d e (nonceNext st).1)) middle w)
      (count : Crypto.RISCV64.Linked.Replay (program base) w last t) (limit : last.length ≤ 32) :
    RoundPath base s d e n st z (first ++ middle ++ last) t

structure RoundResult (base : BitVec 64) (s t : CPU) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) : Prop where
  ready : RoundAt base (loopPC n) t d e n st z
  held : Held s t
  stable : Stable s.mem t.mem (s.reg 2) 992

variable {base d e n st z events} {s t : CPU}

theorem RoundAt.round_pair {d₂ e₂ st₂ z₂}
    (h : RoundAt base (loopPC (n+1)) s d e (n+1) st z) (g : RoundAt base (loopPC (n+1)) t d₂ e₂ (n+1) st₂ z₂)
    (bound : n < 16) (stack : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    ∃ u w ev, RoundPath base s d e n st z ev u ∧ RoundPath base t d₂ e₂ n st₂ z₂ ev w ∧
      RoundResult base s u d e n (nonceReject (nonceNext st).2) (z.merge (draw d e (nonceNext st).1)) ∧ RoundResult base t w d₂ e₂ n (nonceReject (nonceNext st₂).2) (z₂.merge (draw d₂ e₂ (nonceNext st₂).1)) := by
  rw [loopPC,if_neg (Nat.succ_ne_zero n)] at h g
  obtain ⟨u,w,first,p,q⟩ := h.trial g stack pool
  obtain ⟨r,h₁,m₁⟩ := p.result
  obtain ⟨r',g₁,k₁⟩ := q.result
  obtain ⟨v,y,mid,left,right⟩ := r.retry_pair r' (h₁.stack.trans (stack.trans g₁.stack.symm))
  obtain ⟨l,h₂,m₂⟩ := left.result
  obtain ⟨l',g₂,k₂⟩ := right.result
  have hl := h₁.then_run h₂
  have gl := g₁.then_run g₂
  obtain ⟨a₁,a₂,last,c,c',size,⟨o,h₃,m₃⟩,o',g₃,k₃⟩ := l.countdown l' bound
  exact ⟨a₁,a₂,_,.run p left c size,.run q right c' size,
    ⟨o,hl.then_run h₃,control_chain (control_chain m₁ h₁ m₂) hl m₃⟩,
    o',gl.then_run g₃,control_chain (control_chain k₁ g₁ k₂) gl k₃⟩

inductive LoopPath (base : BitVec 64) (d e : Fn) :
    Nat → CPU → NonceState → Slots → List (List Crypto.RISCV64.Access) → CPU → Prop where
  | done {s st z} : LoopPath base d e 0 s st z [] s
  | next {n s st z u t first last} (head : RoundPath base s d e n st z first u)
      (tail : LoopPath base d e n u (nonceReject (nonceNext st).2) (z.merge (draw d e (nonceNext st).1)) last t) :
    LoopPath base d e (n+1) s st z (first ++ last) t

structure LoopResult (base : BitVec 64) (s t : CPU) (d e : Fn) (z : Slots) : Prop where
  active : Active base t d e
  pc : t.pc = base + 0x98c#64
  winner : t.reg 20 = bit64 z.full
  slots : SlotsAt t.mem (t.reg 2) z
  held : Held s t
  stable : Stable s.mem t.mem (s.reg 2) 992

theorem RoundAt.loop_pair {d₂ e₂ st₂ z₂}
    (h : RoundAt base (loopPC n) s d e n st z) (g : RoundAt base (loopPC n) t d₂ e₂ n st₂ z₂)
    (bound : n ≤ 16) (stack : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    ∃ u w ev, LoopPath base d e n s st z ev u ∧ LoopPath base d₂ e₂ n t st₂ z₂ ev w ∧
      LoopResult base s u d e (loop d e n st z) ∧
      LoopResult base t w d₂ e₂ (loop d₂ e₂ n st₂ z₂) := by
  induction n generalizing s t st z st₂ z₂ with
  | zero =>
    exact ⟨s,t,[],.done,.done,⟨h.active,h.pc,h.winner,h.slots,Held.refl s,Stable.refl _ _ _⟩,
      g.active,g.pc,g.winner,g.slots,Held.refl t,Stable.refl _ _ _⟩
  | succ n ih =>
    obtain ⟨u,w,first,p,q,l,k⟩ := h.round_pair g bound stack pool
    obtain ⟨u',w',last,p',q',l',k'⟩ := ih l.ready k.ready (by omega)
      (l.held.stack.trans (stack.trans k.held.stack.symm))
      (l.held.pool.trans (pool.trans k.held.pool.symm))
    exact ⟨u',w',_,.next p p',.next q q',
      ⟨l'.active,l'.pc,l'.winner,l'.slots,l.held.then_run l'.held,control_chain l.stable l.held l'.stable⟩,
      k'.active,k'.pc,k'.winner,k'.slots,k.held.then_run k'.held,control_chain k.stable k.held k'.stable⟩

end Crypto.Secp256k1.Sign.RISCV64
