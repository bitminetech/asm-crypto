import Proofs.Secp256k1PointMul.RISCVNative
import Proofs.Secp256k1Sign.RISCVRetry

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
attribute [local irreducible] runOps observations

def countState (s : CPU) := runOps countControl s
def countTrace (s : CPU) := observations countControl s
def afterCount (n : Nat) := if n = 0 then 0x98c#64 else 0x5ee#64
def loopPC (n : Nat) := if n = 0 then 0x98c#64 else (BitVec.ofNat 64 (setupOffset 2))

variable {base d e n st z} {s t : CPU}

theorem RoundAt.count_run (h : RoundAt base 0x5e6#64 s d e (n+1) st z) (_bound : n < 18) :
    Crypto.RISCV64.Linked.Replay (program base) s (countTrace s) (countState s) :=
  countControl_replay h.pc h.active.context.scalar.point.code
    h.active.context.scalar.point.exec

theorem RoundAt.counted (h : RoundAt base 0x5e6#64 s d e (n+1) st z) (bound : n < 18) :
    Counted s (countState s) n :=
  count_effect s ⟨n,bound⟩ h.counter

theorem RoundAt.count_pair {d₂ e₂ st₂ z₂}
    (h : RoundAt base 0x5e6#64 s d e (n+1) st z) (g : RoundAt base 0x5e6#64 t d₂ e₂ (n+1) st₂ z₂) :
    countTrace s = countTrace t :=
  count_public (h.pc.trans g.pc.symm)

theorem RoundAt.decrement (h : RoundAt base 0x5e6#64 s d e (n+1) st z) (bound : n < 18) :
    RoundAt base (afterCount n) (countState s) d e n st z ∧
    Held s (countState s) ∧ Stable s.mem (countState s).mem (s.reg 2) 992 := by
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

theorem RoundAt.low_seed (h : RoundAt base 0x5ee#64 s d e n st z) (bound : n < 16) :
    Seeded s (runOps testSeed s) n := by
  have f := seed_effect s ⟨n,by omega⟩ h.counter
  simpa only [seedPath,if_pos bound] using f

theorem RoundAt.low_run (h : RoundAt base 0x5ee#64 s d e n st z) :
    Crypto.RISCV64.Linked.Replay (program base) s (observations testSeed s) (runOps testSeed s) :=
  testSeed_replay h.pc h.active.context.scalar.point.code h.active.context.scalar.point.exec

theorem RoundAt.low_branch (h : RoundAt base 0x5ee#64 s d e n st z) (bound : n < 16) :
    RoundAt base (BitVec.ofNat 64 (setupOffset 2)) (runOps testSeed s) d e n st z ∧
    Held s (runOps testSeed s) ∧ Stable s.mem (runOps testSeed s).mem (s.reg 2) 992 := by
  have f := h.low_seed bound
  refine ⟨⟨h.active.control f.frame h.low_run,?_,f.count,?_,?_,f.winner.trans h.winner⟩,
    f.frame.held,?_⟩
  · rw [f.pc,if_pos bound,h.pc,BitVec.add_assoc]
    rfl
  · rw [f.frame.memory,f.frame.held.stack]
    exact h.state
  · rw [f.frame.memory,f.frame.held.stack]
    exact h.slots
  · rw [f.frame.memory]
    exact Stable.refl _ _ _

theorem RoundAt.countdown {d₂ e₂ st₂ z₂}
    (h : RoundAt base 0x5e6#64 s d e (n+1) st z) (g : RoundAt base 0x5e6#64 t d₂ e₂ (n+1) st₂ z₂)
    (bound : n < 16) :
    ∃ u w events, Crypto.RISCV64.Linked.Replay (program base) s events u ∧ Crypto.RISCV64.Linked.Replay (program base) t events w ∧
      events.length ≤ 32 ∧ (RoundAt base (loopPC n) u d e n st z ∧ Held s u ∧ Stable s.mem u.mem (s.reg 2) 992) ∧
      (RoundAt base (loopPC n) w d₂ e₂ n st₂ z₂ ∧ Held t w ∧ Stable t.mem w.mem (t.reg 2) 992) := by
  have fit : n < 18 := by omega
  have left := h.count_run fit
  have right := g.count_run fit
  rw [h.count_pair g] at left
  by_cases zero : n = 0
  · subst n
    exact ⟨_,_,_,left,right,by rw [countTrace,PointMul.RISCV64.observations_length]; decide +kernel,h.decrement fit,g.decrement fit⟩
  have first := h.decrement fit
  have second := g.decrement fit
  rw [afterCount,if_neg zero] at first second
  obtain ⟨l,ls,lk⟩ := first
  obtain ⟨k,ks,kk⟩ := second
  have same := seed_public n (l.pc.trans k.pc.symm) (l.counter.trans k.counter.symm)
  rw [seedPath,if_pos bound] at same
  have a := left.append l.low_run
  rw [same] at a
  obtain ⟨p,p₁,p₂⟩ := l.low_branch bound
  obtain ⟨q,q₁,q₂⟩ := k.low_branch bound
  rw [ls.stack] at p₂
  rw [ks.stack] at q₂
  rw [loopPC,if_neg zero]
  exact ⟨_,_,_,a,right.append k.low_run,
    by rw [List.length_append,countTrace,PointMul.RISCV64.observations_length,PointMul.RISCV64.observations_length]; decide +kernel,⟨p,ls.then_run p₁,lk.trans p₂⟩,q,ks.then_run q₁,kk.trans q₂⟩

end Crypto.Secp256k1.Sign.RISCV64
