import Proofs.Secp256k1Sign.RISCVTrial
import Proofs.Secp256k1Sign.RetryState

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps observations advance

def retryState (s : CPU) := runOps retryControl s
def retryTrace (s : CPU) := observations retryControl s

inductive RetryPath (base : BitVec 64) (s : CPU) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {t events} (start : RoundAt base 0x984#64 s d e n st z)
      (branch : Crypto.RISCV64.Linked.Replay (program base) s (retryTrace s) (retryState s))
      (update : RefreshPath base (retryState s) d e st ByteArray.empty 0 events t) :
    RetryPath base s d e n st z (retryTrace s ++ events) t

variable {base d e n st z events} {s t : CPU}

theorem RoundAt.retry_run (h : RoundAt base 0x984#64 s d e n st z) :
    Crypto.RISCV64.Linked.Replay (program base) s (retryTrace s) (retryState s) :=
  retryControl_replay h.pc h.active.context.scalar.point.code h.active.context.scalar.point.exec

theorem RoundAt.header (_h : RoundAt base 0x984#64 s d e n st z) : Header s (retryState s) false :=
  header_effect s false

theorem RoundAt.restart (h : RoundAt base 0x984#64 s d e n st z) :
    Refresh base (retryState s) d e st ByteArray.empty 0 := by
  have f := h.header
  refine ⟨h.active.control f.frame h.retry_run,?_,?_,?_,f.size⟩
  · rw [f.pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [f.frame.held.stack,f.frame.memory]
    exact h.state
  · rw [f.sep]
    rfl

theorem RoundAt.retry_pair {d₂ e₂ st₂ z₂}
    (h : RoundAt base 0x984#64 s d e n st z) (g : RoundAt base 0x984#64 t d₂ e₂ n st₂ z₂)
    (stack : s.reg 2 = t.reg 2) :
    ∃ u w ev, RetryPath base s d e n st z ev u ∧ RetryPath base t d₂ e₂ n st₂ z₂ ev w := by
  obtain ⟨u,w,ev,p,q⟩ := h.restart.paired g.restart
    (h.header.frame.held.stack.trans (stack.trans g.header.frame.held.stack.symm)) rfl
  have one : retryTrace s = retryTrace t := header_public false (h.pc.trans g.pc.symm)
  refine ⟨u,w,_,.run h h.retry_run p,?_⟩
  rw [one]
  exact .run g g.retry_run q

theorem RetryPath.result (p : RetryPath base s d e n st z events t) :
    RoundAt base 0x5e6#64 t d e n (nonceReject st) z ∧
    Held s t ∧ Stable s.mem t.mem (s.reg 2) 992 := by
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

end Crypto.Secp256k1.Sign.RISCV64
