import Proofs.Secp256k1Sign.ARMRefresh

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.ARM64
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject

structure RoundAt (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (offset : BitVec 64) (s : State) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) : Prop where
  active : Active fast os base a s d e
  pc : s.pc = base + offset
  counter : s.readReg64 .x24 = BitVec.ofNat 64 n
  state : NonceAt s.mem (s.sp) st
  slots : SlotsAt s.mem (s.sp) z
  winner : s.readReg64 .x23 = bit64 z.full

inductive Trial (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (fpcr : BitVec 32) (s : State) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {u t first last} (h : RoundAt fast os base a (BitVec.ofNat 64 (setupOffset 4)) s d e n st z)
      (mac : MacPath fast os base a fpcr 4 s ⟨st.key,st.value⟩ first u)
      (pick : DrawPath os base u d e z last t) :
    Trial fast os base a fpcr s d e n st z (first ++ last) t

variable {fast os base a fpcr d e n st z events} {s t : State}

theorem RoundAt.drawing (h : RoundAt fast os base a (BitVec.ofNat 64 (setupOffset 4)) s d e n st z)
    (mac : MacPath fast os base a fpcr 4 s ⟨st.key,st.value⟩ events t) :
    DrawStart os base t d e z := by
  have after := h.active.after_mac mac
  exact ⟨after.context.scalar,mac.result.pc,after.live,after.frame,mac.step h.slots,
    mac.result.winner.trans h.winner⟩

theorem RoundAt.trial (fpcr fp₂ : BitVec 32) {other d₂ e₂ st₂ z₂}
    (h : RoundAt fast os base a (BitVec.ofNat 64 (setupOffset 4)) s d e n st z) (g : RoundAt fast os base other (BitVec.ofNat 64 (setupOffset 4)) t d₂ e₂ n st₂ z₂)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    ∃ u w ev, Trial fast os base a fpcr s d e n st z ev u ∧ Trial fast os base other fp₂ t d₂ e₂ n st₂ z₂ ev w := by
  have m : MacState s.mem (s.sp) st.key st.value ByteArray.empty := h.state
  have l : MacState t.mem (t.sp) st₂.key st₂.value ByteArray.empty := g.state
  obtain ⟨u,w,first,p,q⟩ := h.active.mac_pair fpcr fp₂ (j := 4) g.active h.pc g.pc
    (m.value_ready _ _) (l.value_ready _ _) rfl stack
  obtain ⟨y,z',last,left,right⟩ := (h.drawing p).paired (g.drawing q)
    (p.held.stack.trans (stack.trans q.held.stack.symm))
    (p.held.pool.trans (pool.trans q.held.pool.symm))
  exact ⟨y,z',_,.run h p left,.run g q right⟩

theorem Trial.result (p : Trial fast os base a fpcr s d e n st z events t) :
    RoundAt fast os base a 0x4ec#64 t d e n (nonceNext st).2 (z.merge (draw d e (nonceNext st).1)) ∧
    Held s t ∧ Stable s.mem t.mem (s.sp) 928 := by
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

end Crypto.Secp256k1.Sign.ARM64
