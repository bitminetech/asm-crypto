import Proofs.Secp256k1Sign.X86Refresh

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject

structure RoundAt (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (offset : BitVec 64) (s : Cpu) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) : Prop where
  active : Active fast os base a s d e
  pc : s.rip = base + offset
  counter : s.regs.get .r13 = BitVec.ofNat 64 n
  state : NonceAt (byteView s.mem) (s.regs.get .rsp) st
  slots : SlotsAt (byteView s.mem) (s.regs.get .rsp) z
  winner : s.regs.get .r12 = bit64 z.full

inductive Trial (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {u t first last} (h : RoundAt fast os base a (BitVec.ofNat 64 (setupOffset 4)) s d e n st z)
      (mac : MacPath fast os base a 4 s ⟨st.key,st.value⟩ first u)
      (pick : DrawPath os base a u d e z last t) :
    Trial fast os base a s d e n st z (first ++ last) t

variable {fast os base a d e n st z events} {s t : Cpu}

theorem RoundAt.drawing (h : RoundAt fast os base a (BitVec.ofNat 64 (setupOffset 4)) s d e n st z)
    (mac : MacPath fast os base a 4 s ⟨st.key,st.value⟩ events t) :
    DrawStart os base a t d e z := by
  have after := h.active.after_mac mac
  exact ⟨after.context.scalar,mac.result.pc,after.live,after.frame,mac.step h.slots,
    mac.result.winner.trans h.winner,after.context.target⟩

theorem RoundAt.trial {other d₂ e₂ st₂ z₂}
    (h : RoundAt fast os base a (BitVec.ofNat 64 (setupOffset 4)) s d e n st z) (g : RoundAt fast os base other (BitVec.ofNat 64 (setupOffset 4)) t d₂ e₂ n st₂ z₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    ∃ u w ev, Trial fast os base a s d e n st z ev u ∧ Trial fast os base other t d₂ e₂ n st₂ z₂ ev w := by
  have m : MacState (byteView s.mem) (s.regs.get .rsp) st.key st.value ByteArray.empty := h.state
  have l : MacState (byteView t.mem) (t.regs.get .rsp) st₂.key st₂.value ByteArray.empty := g.state
  obtain ⟨u,w,first,p,q⟩ := h.active.mac_pair (j := 4) g.active h.pc g.pc
    (m.value_ready _ _) (l.value_ready _ _) rfl stack
  obtain ⟨y,z',last,left,right⟩ := (h.drawing p).paired (g.drawing q)
    (p.held.stack.trans (stack.trans q.held.stack.symm))
    (p.held.pool.trans (pool.trans q.held.pool.symm))
  exact ⟨y,z',_,.run h p left,.run g q right⟩

theorem Trial.result (p : Trial fast os base a s d e n st z events t) :
    RoundAt fast os base a 0x7aa#64 t d e n (nonceNext st).2 (z.merge (draw d e (nonceNext st).1)) ∧
    Held s t ∧ Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 := by
  cases p with
  | @run u _ _ _ h mac pick =>
    have step := mac.result
    obtain ⟨state,digest⟩ := draw_machine h.state step.effect
    have value : nonceValue u = (nonceNext st).1 := by
      unfold nonceValue
      rw [step.stack]
      exact digest
    have out := pick.result
    rw [value] at out
    have same := step.effect.stable h.active.context.scalar.data.shape.space (by decide)
    have more := out.stable
    rw [step.stack] at more
    refine ⟨⟨(h.active.after_mac mac).after_draw pick,out.pc,
      out.counter.trans (step.counter.trans h.counter),?_,out.slots,out.winner⟩,
      mac.held.then_run pick.held,same.trans more⟩
    apply out.mac
    rw [step.stack]
    exact state

end Crypto.Secp256k1.Sign.X86_64
