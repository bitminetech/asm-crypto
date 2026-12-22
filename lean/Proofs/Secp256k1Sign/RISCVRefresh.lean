import Proofs.Secp256k1Sign.RISCVActive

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

structure Refresh (base : BitVec 64) (s : CPU) (d e : Fn) (st : NonceState) (tail : ByteArray) (byte : UInt8) : Prop where
  active : Active base s d e
  pc : s.pc = base + BitVec.ofNat 64 (setupOffset 0)
  state : MacState s.mem (s.reg 2) st.key st.value tail
  sep : UInt8.ofBitVec ((s.reg 6).setWidth 8) = byte
  size : s.reg 5 = BitVec.ofNat 64 (33 + tail.size)

inductive RefreshPath (base : BitVec 64) (s : CPU) (d e : Fn) (st : NonceState) (tail : ByteArray) (byte : UInt8) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {u t first last} (start : Refresh base s d e st tail byte)
      (key : MacPath base 0 s (reseed st.key st.value tail byte) first u)
      (value : MacPath base 1 u ⟨(reseed st.key st.value tail byte).tag,st.value⟩ last t) :
    RefreshPath base s d e st tail byte (first ++ last) t

structure Refreshed (base : BitVec 64) (s t : CPU) (d e : Fn) (st : NonceState) (tail : ByteArray) : Prop where
  active : Active base t d e
  held : Held s t
  pc : t.pc = base + 0x5e6#64
  winner : t.reg 20 = s.reg 20
  counter : t.reg 21 = s.reg 21
  state : MacState t.mem (t.reg 2) st.key st.value tail
  slots : ∀ {z}, SlotsAt s.mem (s.reg 2) z → SlotsAt t.mem (t.reg 2) z
  stable : Stable s.mem t.mem (s.reg 2) 992

variable {base d e st tail byte events} {s t : CPU}

theorem Refresh.ready (h : Refresh base s d e st tail byte) :
    RequestReady (macKind 0) s.mem (s.reg 2) (s.reg 6) (s.reg 5) st.key st.value tail := by
  rw [h.size]
  exact h.state.update_ready _

theorem Refresh.message (h : Refresh base s d e st tail byte) :
    request (macKind 0) (s.reg 6) st.key st.value tail = (reseed st.key st.value tail byte) := by
  change reseed st.key st.value tail (UInt8.ofBitVec ((s.reg 6).setWidth 8)) = _
  rw [h.sep]

theorem Refresh.next (h : Refresh base s d e st tail byte)
    (p : MacPath base 0 s (reseed st.key st.value tail byte) events t) :
    MacState t.mem (t.reg 2) (reseed st.key st.value tail byte).tag st.value tail := by
  have step := p.result.effect
  rw [← h.message] at step ⊢
  rw [p.result.stack]
  exact MacStep.state step h.ready

theorem Refresh.paired {d₂ e₂ st₂ tail₂ byte₂}
    (h : Refresh base s d e st tail byte) (g : Refresh base t d₂ e₂ st₂ tail₂ byte₂)
    (stack : s.reg 2 = t.reg 2) (size : tail.size = tail₂.size) :
    ∃ u w ev, RefreshPath base s d e st tail byte ev u ∧ RefreshPath base t d₂ e₂ st₂ tail₂ byte₂ ev w := by
  obtain ⟨u,w,first,p,q⟩ := h.active.mac_pair g.active h.pc g.pc h.ready g.ready size stack
  rw [h.message] at p
  rw [g.message] at q
  have left := (h.next p).value_ready (u.reg 6) (u.reg 5)
  have right := (g.next q).value_ready (w.reg 6) (w.reg 5)
  obtain ⟨l,k,last,y,z⟩ := Active.mac_pair (j := 1) (h.active.after_mac p)
    (g.active.after_mac q) p.result.pc q.result.pc left right size
    (p.held.stack.trans (stack.trans q.held.stack.symm))
  exact ⟨l,k,_,.run h p y,.run g q z⟩

theorem RefreshPath.result (p : RefreshPath base s d e st tail byte events t) :
    Refreshed base s t d e (advance st.key st.value tail byte) tail := by
  cases p with
  | run start key value =>
    have mid := start.active.after_mac key
    have same := key.result.effect.stable start.active.context.scalar.data.shape.space (by decide)
    have rest := value.result.effect.stable mid.context.scalar.data.shape.space (by decide)
    rw [key.result.stack] at rest
    refine ⟨mid.after_mac value,key.held.then_run value.held,value.result.pc,
      value.result.winner.trans key.result.winner,value.result.counter.trans key.result.counter,
      ?_,fun old => value.step (key.step old),same.trans rest⟩
    rw [value.result.stack]
    exact mac_value value.result.effect (start.next key)

end Crypto.Secp256k1.Sign.RISCV64
