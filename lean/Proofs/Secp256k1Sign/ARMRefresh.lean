import Proofs.Secp256k1Sign.ARMActive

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

structure Refresh (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) (d e : Fn) (st : NonceState) (tail : ByteArray) (byte : UInt8) : Prop where
  active : Active fast os base a s d e
  pc : s.pc = base + BitVec.ofNat 64 (setupOffset 2)
  state : MacState s.mem (s.sp) st.key st.value tail
  sep : UInt8.ofBitVec ((s.readReg64 .x10).setWidth 8) = byte
  size : s.readReg64 .x9 = BitVec.ofNat 64 (33 + tail.size)

inductive RefreshPath (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (fpcr : BitVec 32) (s : State) (d e : Fn) (st : NonceState) (tail : ByteArray) (byte : UInt8) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {u t first last} (start : Refresh fast os base a s d e st tail byte)
      (key : MacPath fast os base a fpcr 2 s (reseed st.key st.value tail byte) first u)
      (value : MacPath fast os base a fpcr 3 u ⟨(reseed st.key st.value tail byte).tag,st.value⟩ last t) :
    RefreshPath fast os base a fpcr s d e st tail byte (first ++ last) t

structure Refreshed (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s t : State) (d e : Fn) (st : NonceState) (tail : ByteArray) : Prop where
  active : Active fast os base a t d e
  held : Held s t
  pc : t.pc = base + 0x2c4#64
  winner : t.readReg64 .x23 = s.readReg64 .x23
  counter : t.readReg64 .x24 = s.readReg64 .x24
  state : MacState t.mem (t.sp) st.key st.value tail
  slots : ∀ {z}, SlotsAt s.mem (s.sp) z → SlotsAt t.mem (t.sp) z
  stable : Stable s.mem t.mem (s.sp) 928

variable {fast os base a fpcr d e st tail byte events} {s t : State}

theorem Refresh.ready (h : Refresh fast os base a s d e st tail byte) :
    RequestReady (macKind 2) s.mem (s.sp) (s.readReg64 .x10) (s.readReg64 .x9) st.key st.value tail := by
  rw [h.size]
  exact h.state.update_ready _

theorem Refresh.message (h : Refresh fast os base a s d e st tail byte) :
    request (macKind 2) (s.readReg64 .x10) st.key st.value tail = (reseed st.key st.value tail byte) := by
  change reseed st.key st.value tail (UInt8.ofBitVec ((s.readReg64 .x10).setWidth 8)) = _
  rw [h.sep]

theorem Refresh.next (h : Refresh fast os base a s d e st tail byte)
    (p : MacPath fast os base a fpcr 2 s (reseed st.key st.value tail byte) events t) :
    MacState t.mem (t.sp) (reseed st.key st.value tail byte).tag st.value tail := by
  have step := p.result.effect
  rw [← h.message] at step ⊢
  rw [p.result.stack]
  exact MacStep.state step h.ready

theorem Refresh.paired (fpcr fp₂ : BitVec 32) {other d₂ e₂ st₂ tail₂ byte₂}
    (h : Refresh fast os base a s d e st tail byte) (g : Refresh fast os base other t d₂ e₂ st₂ tail₂ byte₂)
    (stack : s.sp = t.sp) (size : tail.size = tail₂.size) :
    ∃ u w ev, RefreshPath fast os base a fpcr s d e st tail byte ev u ∧ RefreshPath fast os base other fp₂ t d₂ e₂ st₂ tail₂ byte₂ ev w := by
  obtain ⟨u,w,first,p,q⟩ := h.active.mac_pair fpcr fp₂ g.active h.pc g.pc h.ready g.ready size stack
  rw [h.message] at p
  rw [g.message] at q
  have left := (h.next p).value_ready (u.readReg64 .x10) (u.readReg64 .x9)
  have right := (g.next q).value_ready (w.readReg64 .x10) (w.readReg64 .x9)
  obtain ⟨l,k,last,y,z⟩ := Active.mac_pair fpcr fp₂ (j := 3) (h.active.after_mac p)
    (g.active.after_mac q) p.result.pc q.result.pc left right size
    (p.held.stack.trans (stack.trans q.held.stack.symm))
  exact ⟨l,k,_,.run h p y,.run g q z⟩

theorem RefreshPath.result (p : RefreshPath fast os base a fpcr s d e st tail byte events t) :
    Refreshed fast os base a s t d e (advance st.key st.value tail byte) tail := by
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

end Crypto.Secp256k1.Sign.ARM64
