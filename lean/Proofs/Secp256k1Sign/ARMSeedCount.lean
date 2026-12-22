import Proofs.Secp256k1Sign.ARMLoop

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
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runDecoded decodedEvents advance

structure SeedCount (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) (d e : Fn) (n : Nat) (st : NonceState) (tail : ByteArray) : Prop where
  active : Active fast os base a s d e
  pc : s.pc = base + 0x2c4#64
  counter : s.readReg64 .x24 = BitVec.ofNat 64 (n+1)
  winner : s.readReg64 .x23 = 0
  state : MacState s.mem (s.sp) st.key st.value tail

structure SeedAfter (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s t : State) (d e : Fn) (n : Nat) (st : NonceState) (tail : ByteArray) : Prop where
  active : Active fast os base a t d e
  pc : t.pc = base + afterCount n
  counter : t.readReg64 .x24 = BitVec.ofNat 64 n
  winner : t.readReg64 .x23 = 0
  state : MacState t.mem (t.sp) st.key st.value tail
  held : Held s t
  stable : Stable s.mem t.mem (s.sp) 928

variable {fast os base a d e n st tail} {s t u : State}

theorem SeedCount.count_run (h : SeedCount fast os base a s d e n st tail) (bound : n < 17) :
    Crypto.ARM64.Linked.LinkedExecution (program os base) s (countTrace s) (countState s) :=
  countControl_replay h.pc h.active.context.scalar.point.code
    h.active.live ⟨n,bound⟩ h.counter

theorem SeedCount.counted (h : SeedCount fast os base a s d e n st tail) (bound : n < 17) :
    Counted s (countState s) n :=
  count_effect s ⟨n,bound⟩ h.counter

theorem SeedCount.count_pair {other d₂ e₂ st₂ tail₂}
    (h : SeedCount fast os base a s d e n st tail) (g : SeedCount fast os base other t d₂ e₂ n st₂ tail₂) (stack : s.sp = t.sp) :
    countTrace s = countTrace t :=
  count_public (h.pc.trans g.pc.symm) stack (h.counter.trans g.counter.symm)

theorem SeedCount.decrement (h : SeedCount fast os base a s d e n st tail) (bound : n < 17) :
    SeedAfter fast os base a s (countState s) d e n st tail := by
  have f := h.counted bound
  refine ⟨h.active.control f.frame (h.count_run bound),?_,f.count,f.winner.trans h.winner,?_,f.frame.held,?_⟩
  · rw [f.pc,h.pc,BitVec.add_assoc]
    unfold afterCount
    split <;> rfl
  · rw [f.frame.memory,f.frame.held.stack]
    exact h.state
  · rw [f.frame.memory]
    exact Stable.refl _ _ _

theorem SeedCount.paired {other d₂ e₂ st₂ tail₂}
    (h : SeedCount fast os base a s d e n st tail) (g : SeedCount fast os base other t d₂ e₂ n st₂ tail₂)
    (bound : n < 17) (stack : s.sp = t.sp) :
    ∃ u w ev, Crypto.ARM64.Linked.LinkedExecution (program os base) s ev u ∧ Crypto.ARM64.Linked.LinkedExecution (program os base) t ev w ∧
      ev.length ≤ 8 ∧ SeedAfter fast os base a s u d e n st tail ∧ SeedAfter fast os base other t w d₂ e₂ n st₂ tail₂ := by
  have left := h.count_run bound
  rw [h.count_pair g stack] at left
  exact ⟨_,_,_,left,g.count_run bound,by rw [countTrace,Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel,h.decrement bound,g.decrement bound⟩

theorem SeedAfter.ready (h : SeedAfter fast os base a s t d e 16 st tail) :
    ∃ x y, RoundAt fast os base a (loopPC 16) t d e 16 st ⟨false,x,y⟩ :=
  ⟨_,_,h.active,h.pc,h.counter,h.state.forget,SlotsAt.initial _ _,h.winner⟩

end Crypto.Secp256k1.Sign.ARM64
