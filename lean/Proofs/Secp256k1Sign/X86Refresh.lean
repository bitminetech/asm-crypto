import Proofs.Secp256k1Sign.X86Active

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

structure Refresh (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (st : NonceState) (tail : ByteArray) (byte : UInt8) : Prop where
  active : Active fast os base a s d e
  pc : s.rip = base + BitVec.ofNat 64 (setupOffset 2)
  state : MacState (byteView s.mem) (s.regs.get .rsp) st.key st.value tail
  sep : UInt8.ofBitVec ((s.regs.get .rbx).setWidth 8) = byte
  size : s.regs.get .rdx = BitVec.ofNat 64 (33 + tail.size)

inductive RefreshPath (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (st : NonceState) (tail : ByteArray) (byte : UInt8) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {u t first last} (start : Refresh fast os base a s d e st tail byte)
      (key : MacPath fast os base a 2 s (reseed st.key st.value tail byte) first u)
      (value : MacPath fast os base a 3 u ⟨(reseed st.key st.value tail byte).tag,st.value⟩ last t) :
    RefreshPath fast os base a s d e st tail byte (first ++ last) t

structure Refreshed (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s t : Cpu) (d e : Fn) (st : NonceState) (tail : ByteArray) : Prop where
  active : Active fast os base a t d e
  held : Held s t
  pc : t.rip = base + 0x467#64
  winner : t.regs.get .r12 = s.regs.get .r12
  counter : t.regs.get .r13 = s.regs.get .r13
  state : MacState (byteView t.mem) (t.regs.get .rsp) st.key st.value tail
  slots : ∀ {z}, SlotsAt (byteView s.mem) (s.regs.get .rsp) z → SlotsAt (byteView t.mem) (t.regs.get .rsp) z
  stable : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920

variable {fast os base a d e st tail byte events} {s t : Cpu}

theorem Refresh.ready (h : Refresh fast os base a s d e st tail byte) :
    RequestReady (macKind 2) (byteView s.mem) (s.regs.get .rsp) (s.regs.get .rbx) (s.regs.get .rdx) st.key st.value tail := by
  rw [h.size]
  exact h.state.update_ready _

theorem Refresh.message (h : Refresh fast os base a s d e st tail byte) :
    request (macKind 2) (s.regs.get .rbx) st.key st.value tail = (reseed st.key st.value tail byte) := by
  change reseed st.key st.value tail (UInt8.ofBitVec ((s.regs.get .rbx).setWidth 8)) = _
  rw [h.sep]

theorem Refresh.next (h : Refresh fast os base a s d e st tail byte)
    (p : MacPath fast os base a 2 s (reseed st.key st.value tail byte) events t) :
    MacState (byteView t.mem) (t.regs.get .rsp) (reseed st.key st.value tail byte).tag st.value tail := by
  have step := p.result.effect
  rw [← h.message] at step ⊢
  rw [p.result.stack]
  exact MacStep.state step h.ready

theorem Refresh.paired {other d₂ e₂ st₂ tail₂ byte₂}
    (h : Refresh fast os base a s d e st tail byte) (g : Refresh fast os base other t d₂ e₂ st₂ tail₂ byte₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (size : tail.size = tail₂.size) :
    ∃ u w ev, RefreshPath fast os base a s d e st tail byte ev u ∧ RefreshPath fast os base other t d₂ e₂ st₂ tail₂ byte₂ ev w := by
  obtain ⟨u,w,first,p,q⟩ := h.active.mac_pair g.active h.pc g.pc h.ready g.ready size stack
  rw [h.message] at p
  rw [g.message] at q
  have left := (h.next p).value_ready (u.regs.get .rbx) (u.regs.get .rdx)
  have right := (g.next q).value_ready (w.regs.get .rbx) (w.regs.get .rdx)
  obtain ⟨l,k,last,y,z⟩ := Active.mac_pair (j := 3) (h.active.after_mac p)
    (g.active.after_mac q) p.result.pc q.result.pc left right size
    (p.held.stack.trans (stack.trans q.held.stack.symm))
  exact ⟨l,k,_,.run h p y,.run g q z⟩

theorem RefreshPath.result (p : RefreshPath fast os base a s d e st tail byte events t) :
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

end Crypto.Secp256k1.Sign.X86_64
