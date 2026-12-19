import Proofs.Secp256k1Sign.ARMTrial
import Proofs.Secp256k1Sign.RetryState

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
attribute [local irreducible] runDecoded decodedEvents advance

def retryState (s : State) := runDecoded retryControl s
def retryTrace (s : State) := decodedEvents retryControl s

inductive RetryPath (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (fpcr : BitVec 32) (s : State) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {t events} (start : RoundAt fast os base a 0x4ec#64 s d e n st z)
      (branch : Crypto.ARM64.Linked.LinkedExecution (program os base) s (retryTrace s) (retryState s))
      (update : RefreshPath fast os base a fpcr (retryState s) d e st ByteArray.empty 0 events t) :
    RetryPath fast os base a fpcr s d e n st z (retryTrace s ++ events) t

variable {fast os base a fpcr d e n st z events} {s t : State}

theorem RoundAt.retry_run (h : RoundAt fast os base a 0x4ec#64 s d e n st z) :
    Crypto.ARM64.Linked.LinkedExecution (program os base) s (retryTrace s) (retryState s) :=
  retryControl_replay h.pc h.active.context.scalar.point.code h.active.live

theorem RoundAt.header (_h : RoundAt fast os base a 0x4ec#64 s d e n st z) : Header s (retryState s) false :=
  header_effect s false

theorem RoundAt.restart (h : RoundAt fast os base a 0x4ec#64 s d e n st z) :
    Refresh fast os base a (retryState s) d e st ByteArray.empty 0 := by
  have f := h.header
  refine ⟨h.active.control f.frame h.retry_run,?_,?_,?_,f.size⟩
  · rw [f.pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [f.frame.held.stack,f.frame.memory]
    exact h.state
  · rw [f.sep]
    rfl

theorem RoundAt.retry_pair (fpcr fp₂ : BitVec 32) {other d₂ e₂ st₂ z₂}
    (h : RoundAt fast os base a 0x4ec#64 s d e n st z) (g : RoundAt fast os base other 0x4ec#64 t d₂ e₂ n st₂ z₂)
    (stack : s.sp = t.sp) :
    ∃ u w ev, RetryPath fast os base a fpcr s d e n st z ev u ∧ RetryPath fast os base other fp₂ t d₂ e₂ n st₂ z₂ ev w := by
  obtain ⟨u,w,ev,p,q⟩ := h.restart.paired fpcr fp₂ g.restart
    (h.header.frame.held.stack.trans (stack.trans g.header.frame.held.stack.symm)) rfl
  have one : retryTrace s = retryTrace t := header_public false (h.pc.trans g.pc.symm) stack
  refine ⟨u,w,_,.run h h.retry_run p,?_⟩
  rw [one]
  exact .run g g.retry_run q

theorem RetryPath.result (p : RetryPath fast os base a fpcr s d e n st z events t) :
    RoundAt fast os base a 0x2c4#64 t d e n (nonceReject st) z ∧
    Held s t ∧ Stable s.mem t.mem (s.sp) 928 := by
  cases p with
  | run h _ path =>
    have f := h.header
    have out := path.result
    rw [advance_empty] at out
    refine ⟨⟨out.active,out.pc,out.counter.trans (f.count.trans h.counter),out.state,?_,
      out.winner.trans (f.winner.trans h.winner)⟩,f.frame.held.then_run out.held,?_⟩
    · apply out.slots
      rw [f.frame.memory,f.frame.held.stack]
      exact h.slots
    · have same := out.stable
      rw [f.frame.memory,f.frame.held.stack] at same
      exact same

end Crypto.Secp256k1.Sign.ARM64
