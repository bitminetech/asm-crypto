import Proofs.Secp256k1ECDH.X86Prefix
import Proofs.Secp256k1Sign.X86Retry

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps parentTrace

def countState (s : Cpu) := runOps countControl s
def countTrace (s : Cpu) := parentTrace countControl s
def afterCount (n : Nat) := if n = 0 then 0x7b6#64 else (BitVec.ofNat 64 (setupOffset 4))
def loopPC (n : Nat) := if n = 0 then 0x7b6#64 else (BitVec.ofNat 64 (setupOffset 4))

variable {fast os base a d e n st z} {s t : Cpu}

theorem RoundAt.count_target (h : RoundAt fast os base a 0x467#64 s d e (n+1) st z) : canonical (s.rip + 0x34f#64) = true := by
  rw [h.pc,BitVec.add_assoc]
  exact h.active.exitTarget

theorem RoundAt.count_run (h : RoundAt fast os base a 0x467#64 s d e (n+1) st z) (bound : n < 17) :
    Crypto.X86_64.Linked.LinkedReplay (family os base) a s (countTrace s) (countState s) :=
  countControl_replay h.pc h.active.context.scalar.point.code
    h.active.live ⟨n,bound⟩ h.counter h.count_target

theorem RoundAt.counted (h : RoundAt fast os base a 0x467#64 s d e (n+1) st z) (bound : n < 17) :
    Counted s (countState s) n :=
  count_effect s ⟨n,bound⟩ h.counter h.active.live h.count_target

theorem RoundAt.count_pair {other d₂ e₂ st₂ z₂}
    (h : RoundAt fast os base a 0x467#64 s d e (n+1) st z) (g : RoundAt fast os base other 0x467#64 t d₂ e₂ (n+1) st₂ z₂) :
    countTrace s = countTrace t :=
  count_public (h.pc.trans g.pc.symm) h.active.live g.active.live

theorem RoundAt.decrement (h : RoundAt fast os base a 0x467#64 s d e (n+1) st z) (bound : n < 17) :
    RoundAt fast os base a (afterCount n) (countState s) d e n st z ∧
    Held s (countState s) ∧ Stable (byteView s.mem) (byteView (countState s).mem) (s.regs.get .rsp) 920 := by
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
    (h : RoundAt fast os base a 0x467#64 s d e (n+1) st z) (g : RoundAt fast os base other 0x467#64 t d₂ e₂ (n+1) st₂ z₂)
    (bound : n < 16) :
    ∃ u w events, Crypto.X86_64.Linked.LinkedReplay (family os base) a s events u ∧ Crypto.X86_64.Linked.LinkedReplay (family os base) other t events w ∧
      events.length ≤ 32 ∧ (RoundAt fast os base a (loopPC n) u d e n st z ∧ Held s u ∧ Stable (byteView s.mem) (byteView u.mem) (s.regs.get .rsp) 920) ∧
      (RoundAt fast os base other (loopPC n) w d₂ e₂ n st₂ z₂ ∧ Held t w ∧ Stable (byteView t.mem) (byteView w.mem) (t.regs.get .rsp) 920) := by
  have fit : n < 17 := by omega
  have left := h.count_run fit
  have right := g.count_run fit
  rw [h.count_pair g] at left
  exact ⟨_,_,_,left,right,by rw [countTrace,ECDH.X86_64.parent_trace_length]; decide +kernel,h.decrement fit,g.decrement fit⟩

end Crypto.Secp256k1.Sign.X86_64
