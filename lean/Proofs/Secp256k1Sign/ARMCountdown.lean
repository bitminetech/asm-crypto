import Proofs.Secp256k1Sign.ARMRetry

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
attribute [local irreducible] runDecoded decodedEvents

def countState (s : State) := runDecoded countControl s
def countTrace (s : State) := decodedEvents countControl s
def afterCount (n : Nat) := if n = 0 then 0x4f8#64 else (BitVec.ofNat 64 (setupOffset 4))
def loopPC (n : Nat) := if n = 0 then 0x4f8#64 else (BitVec.ofNat 64 (setupOffset 4))

variable {fast os base a d e n st z} {s t : State}

theorem RoundAt.count_run (h : RoundAt fast os base a 0x2c4#64 s d e (n+1) st z) (bound : n < 17) :
    Crypto.ARM64.Linked.LinkedExecution (program os base) s (countTrace s) (countState s) :=
  countControl_replay h.pc h.active.context.scalar.point.code
    h.active.live ⟨n,bound⟩ h.counter

theorem RoundAt.counted (h : RoundAt fast os base a 0x2c4#64 s d e (n+1) st z) (bound : n < 17) :
    Counted s (countState s) n :=
  count_effect s ⟨n,bound⟩ h.counter

theorem RoundAt.count_pair {other d₂ e₂ st₂ z₂}
    (h : RoundAt fast os base a 0x2c4#64 s d e (n+1) st z) (g : RoundAt fast os base other 0x2c4#64 t d₂ e₂ (n+1) st₂ z₂) (stack : s.sp = t.sp) :
    countTrace s = countTrace t :=
  count_public (h.pc.trans g.pc.symm) stack (h.counter.trans g.counter.symm)

theorem RoundAt.decrement (h : RoundAt fast os base a 0x2c4#64 s d e (n+1) st z) (bound : n < 17) :
    RoundAt fast os base a (afterCount n) (countState s) d e n st z ∧
    Held s (countState s) ∧ Stable s.mem (countState s).mem (s.sp) 928 := by
  have f := h.counted bound
  refine ⟨⟨h.active.control f.frame (h.count_run bound),?_,f.count,?_,?_,f.winner.trans h.winner⟩,
    f.frame.held,?_⟩
  · rw [f.pc,h.pc,BitVec.add_assoc]
    unfold afterCount
    split <;> rfl
  · rw [f.frame.memory,f.frame.held.stack]
    exact h.state
  · rw [f.frame.memory,f.frame.held.stack]
    exact h.slots
  · rw [f.frame.memory]
    exact Stable.refl _ _ _


theorem RoundAt.countdown {other d₂ e₂ st₂ z₂}
    (h : RoundAt fast os base a 0x2c4#64 s d e (n+1) st z) (g : RoundAt fast os base other 0x2c4#64 t d₂ e₂ (n+1) st₂ z₂)
    (bound : n < 16) (stack : s.sp = t.sp) :
    ∃ u w events, Crypto.ARM64.Linked.LinkedExecution (program os base) s events u ∧ Crypto.ARM64.Linked.LinkedExecution (program os base) t events w ∧
      events.length ≤ 32 ∧ (RoundAt fast os base a (loopPC n) u d e n st z ∧ Held s u ∧ Stable s.mem u.mem (s.sp) 928) ∧
      (RoundAt fast os base other (loopPC n) w d₂ e₂ n st₂ z₂ ∧ Held t w ∧ Stable t.mem w.mem (t.sp) 928) := by
  have fit : n < 17 := by omega
  have left := h.count_run fit
  have right := g.count_run fit
  rw [h.count_pair g stack] at left
  exact ⟨_,_,_,left,right,by rw [countTrace,Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel,h.decrement fit,g.decrement fit⟩

end Crypto.Secp256k1.Sign.ARM64
