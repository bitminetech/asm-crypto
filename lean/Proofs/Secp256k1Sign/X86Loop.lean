import Proofs.Secp256k1Sign.X86Countdown

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps parentTrace advance

theorem control_chain {s u t : Cpu}
    (h : Stable (byteView s.mem) (byteView u.mem) (s.regs.get .rsp) 920) (held : Held s u)
    (g : Stable (byteView u.mem) (byteView t.mem) (u.regs.get .rsp) 920) :
    Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 := by
  rw [held.stack] at g
  exact h.trans g

inductive RoundPath (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {u w t first middle last}
      (candidate : Trial fast os base a s d e (n+1) st z first u)
      (refresh : RetryPath fast os base a u d e (n+1) (nonceNext st).2 (z.merge (draw d e (nonceNext st).1)) middle w)
      (count : Crypto.X86_64.Linked.LinkedReplay (family os base) a w last t) (limit : last.length ≤ 32) :
    RoundPath fast os base a s d e n st z (first ++ middle ++ last) t

structure RoundResult (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s t : Cpu) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) : Prop where
  ready : RoundAt fast os base a (loopPC n) t d e n st z
  held : Held s t
  stable : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920

variable {fast os base a d e n st z events} {s t : Cpu}

theorem RoundAt.round_pair {other d₂ e₂ st₂ z₂}
    (h : RoundAt fast os base a (loopPC (n+1)) s d e (n+1) st z) (g : RoundAt fast os base other (loopPC (n+1)) t d₂ e₂ (n+1) st₂ z₂)
    (bound : n < 16) (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    ∃ u w ev, RoundPath fast os base a s d e n st z ev u ∧ RoundPath fast os base other t d₂ e₂ n st₂ z₂ ev w ∧
      RoundResult fast os base a s u d e n (nonceReject (nonceNext st).2) (z.merge (draw d e (nonceNext st).1)) ∧ RoundResult fast os base other t w d₂ e₂ n (nonceReject (nonceNext st₂).2) (z₂.merge (draw d₂ e₂ (nonceNext st₂).1)) := by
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

inductive LoopPath (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (d e : Fn) :
    Nat → Cpu → NonceState → Slots → List Crypto.X86_64.Event → Cpu → Prop where
  | done {s st z} : LoopPath fast os base a d e 0 s st z [] s
  | next {n s st z u t first last} (head : RoundPath fast os base a s d e n st z first u)
      (tail : LoopPath fast os base a d e n u (nonceReject (nonceNext st).2) (z.merge (draw d e (nonceNext st).1)) last t) :
    LoopPath fast os base a d e (n+1) s st z (first ++ last) t

structure LoopResult (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s t : Cpu) (d e : Fn) (z : Slots) : Prop where
  active : Active fast os base a t d e
  pc : t.rip = base + 0x7b6#64
  winner : t.regs.get .r12 = bit64 z.full
  slots : SlotsAt (byteView t.mem) (t.regs.get .rsp) z
  held : Held s t
  stable : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920

theorem RoundAt.loop_pair {other d₂ e₂ st₂ z₂}
    (h : RoundAt fast os base a (loopPC n) s d e n st z) (g : RoundAt fast os base other (loopPC n) t d₂ e₂ n st₂ z₂)
    (bound : n ≤ 16) (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    ∃ u w ev, LoopPath fast os base a d e n s st z ev u ∧ LoopPath fast os base other d₂ e₂ n t st₂ z₂ ev w ∧
      LoopResult fast os base a s u d e (loop d e n st z) ∧
      LoopResult fast os base other t w d₂ e₂ (loop d₂ e₂ n st₂ z₂) := by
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

end Crypto.Secp256k1.Sign.X86_64
