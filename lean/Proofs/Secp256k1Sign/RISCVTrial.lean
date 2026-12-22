import Proofs.Secp256k1Sign.RISCVRefresh

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.RISCV64
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject

structure RoundAt (base : BitVec 64) (offset : BitVec 64) (s : CPU) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) : Prop where
  active : Active base s d e
  pc : s.pc = base + offset
  counter : s.reg 21 = BitVec.ofNat 64 n
  state : NonceAt s.mem (s.reg 2) st
  slots : SlotsAt s.mem (s.reg 2) z
  winner : s.reg 20 = bit64 z.full

inductive Trial (base : BitVec 64) (s : CPU) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {u t first last} (h : RoundAt base (BitVec.ofNat 64 (setupOffset 2)) s d e n st z)
      (mac : MacPath base 2 s ⟨st.key,st.value⟩ first u)
      (pick : DrawPath base u d e z last t) :
    Trial base s d e n st z (first ++ last) t

variable {base d e n st z events} {s t : CPU}

theorem RoundAt.drawing (h : RoundAt base (BitVec.ofNat 64 (setupOffset 2)) s d e n st z)
    (mac : MacPath base 2 s ⟨st.key,st.value⟩ events t) :
    DrawStart base t d e z := by
  have after := h.active.after_mac mac
  exact ⟨after.context.scalar,mac.result.pc,after.frame,mac.step h.slots,
    mac.result.winner.trans h.winner,after.context.table⟩

theorem RoundAt.trial {d₂ e₂ st₂ z₂}
    (h : RoundAt base (BitVec.ofNat 64 (setupOffset 2)) s d e n st z) (g : RoundAt base (BitVec.ofNat 64 (setupOffset 2)) t d₂ e₂ n st₂ z₂)
    (stack : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    ∃ u w ev, Trial base s d e n st z ev u ∧ Trial base t d₂ e₂ n st₂ z₂ ev w := by
  have m : MacState s.mem (s.reg 2) st.key st.value ByteArray.empty := h.state
  have l : MacState t.mem (t.reg 2) st₂.key st₂.value ByteArray.empty := g.state
  obtain ⟨u,w,first,p,q⟩ := h.active.mac_pair (j := 2) g.active h.pc g.pc
    (m.value_ready _ _) (l.value_ready _ _) rfl stack
  obtain ⟨y,z',last,left,right⟩ := (h.drawing p).paired (g.drawing q)
    (p.held.stack.trans (stack.trans q.held.stack.symm))
    (p.held.pool.trans (pool.trans q.held.pool.symm))
  exact ⟨y,z',_,.run h p left,.run g q right⟩

theorem Trial.result (p : Trial base s d e n st z events t) :
    RoundAt base 0x984#64 t d e n (nonceNext st).2 (z.merge (draw d e (nonceNext st).1)) ∧
    Held s t ∧ Stable s.mem t.mem (s.reg 2) 992 := by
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

end Crypto.Secp256k1.Sign.RISCV64
