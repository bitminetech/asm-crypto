import Proofs.Secp256k1Sign.X86Trial
import Proofs.Secp256k1Sign.RetryState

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
attribute [local irreducible] runOps parentTrace advance

def retryState (s : Cpu) := runOps retryControl s
def retryTrace (s : Cpu) := parentTrace retryControl s

inductive RetryPath (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (n : Nat) (st : NonceState) (z : Slots) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {t events} (start : RoundAt fast os base a 0x7aa#64 s d e n st z)
      (branch : Crypto.X86_64.Linked.LinkedReplay (family os base) a s (retryTrace s) (retryState s))
      (update : RefreshPath fast os base a (retryState s) d e st ByteArray.empty 0 events t) :
    RetryPath fast os base a s d e n st z (retryTrace s ++ events) t

variable {fast os base a d e n st z events} {s t : Cpu}

theorem RoundAt.retry_target (h : RoundAt fast os base a 0x7aa#64 s d e n st z) : canonical (s.rip - 0x3ff#64) = true := by
  rw [h.pc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  exact h.active.retry

theorem RoundAt.retry_run (h : RoundAt fast os base a 0x7aa#64 s d e n st z) :
    Crypto.X86_64.Linked.LinkedReplay (family os base) a s (retryTrace s) (retryState s) :=
  retryControl_replay h.pc h.active.context.scalar.point.code h.active.live h.retry_target

theorem RoundAt.header (h : RoundAt fast os base a 0x7aa#64 s d e n st z) : Header s (retryState s) false :=
  header_effect s false h.active.live (fun _ => h.retry_target)

theorem RoundAt.restart (h : RoundAt fast os base a 0x7aa#64 s d e n st z) :
    Refresh fast os base a (retryState s) d e st ByteArray.empty 0 := by
  have f := h.header
  refine ⟨h.active.control f.frame h.retry_run,?_,?_,?_,f.size⟩
  · rw [f.pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [f.frame.held.stack,f.frame.memory]
    exact h.state
  · rw [f.sep]
    rfl

theorem RoundAt.retry_pair {other d₂ e₂ st₂ z₂}
    (h : RoundAt fast os base a 0x7aa#64 s d e n st z) (g : RoundAt fast os base other 0x7aa#64 t d₂ e₂ n st₂ z₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u w ev, RetryPath fast os base a s d e n st z ev u ∧ RetryPath fast os base other t d₂ e₂ n st₂ z₂ ev w := by
  obtain ⟨u,w,ev,p,q⟩ := h.restart.paired g.restart
    (h.header.frame.held.stack.trans (stack.trans g.header.frame.held.stack.symm)) rfl
  have one : retryTrace s = retryTrace t := header_public false (h.pc.trans g.pc.symm) h.active.live g.active.live
  refine ⟨u,w,_,.run h h.retry_run p,?_⟩
  rw [one]
  exact .run g g.retry_run q

theorem RetryPath.result (p : RetryPath fast os base a s d e n st z events t) :
    RoundAt fast os base a 0x467#64 t d e n (nonceReject st) z ∧
    Held s t ∧ Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 := by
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

end Crypto.Secp256k1.Sign.X86_64
