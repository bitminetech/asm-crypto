import Proofs.Secp256k1Sign.RISCVSeedBranch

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

structure SeedCount (base : BitVec 64) (s : CPU) (d e : Fn) (n : Nat) (st : NonceState) (tail : ByteArray) : Prop where
  active : Active base s d e
  pc : s.pc = base + 0x5e6#64
  counter : s.reg 21 = BitVec.ofNat 64 (n+1)
  winner : s.reg 20 = 0
  state : MacState s.mem (s.reg 2) st.key st.value tail

structure SeedAfter (base : BitVec 64) (s t : CPU) (d e : Fn) (n : Nat) (st : NonceState) (tail : ByteArray) : Prop where
  active : Active base t d e
  pc : t.pc = base + afterCount n
  counter : t.reg 21 = BitVec.ofNat 64 n
  winner : t.reg 20 = 0
  state : MacState t.mem (t.reg 2) st.key st.value tail
  held : Held s t
  stable : Stable s.mem t.mem (s.reg 2) 992

variable {base d e n st tail} {s t u : CPU}

theorem SeedCount.count_run (h : SeedCount base s d e n st tail) (_bound : n < 18) :
    Crypto.RISCV64.Linked.Replay (program base) s (countTrace s) (countState s) :=
  countControl_replay h.pc h.active.context.scalar.point.code
    h.active.context.scalar.point.exec

theorem SeedCount.counted (h : SeedCount base s d e n st tail) (bound : n < 18) :
    Counted s (countState s) n :=
  count_effect s ⟨n,bound⟩ h.counter

theorem SeedCount.count_pair {d₂ e₂ st₂ tail₂}
    (h : SeedCount base s d e n st tail) (g : SeedCount base t d₂ e₂ n st₂ tail₂) :
    countTrace s = countTrace t :=
  count_public (h.pc.trans g.pc.symm)

theorem SeedCount.decrement (h : SeedCount base s d e n st tail) (bound : n < 18) :
    SeedAfter base s (countState s) d e n st tail := by
  have f := h.counted bound
  refine ⟨h.active.control f.frame (h.count_run bound),?_,f.count,f.winner.trans h.winner,?_,f.frame.held,?_⟩
  · rw [f.pc,h.pc,BitVec.add_assoc]
    unfold afterCount
    split <;> rfl
  · rw [f.frame.memory,f.frame.held.stack]
    exact h.state
  · rw [f.frame.memory]
    exact Stable.refl _ _ _

theorem SeedCount.paired {d₂ e₂ st₂ tail₂}
    (h : SeedCount base s d e n st tail) (g : SeedCount base t d₂ e₂ n st₂ tail₂)
    (bound : n < 18) (_stack : s.reg 2 = t.reg 2) :
    ∃ u w ev, Crypto.RISCV64.Linked.Replay (program base) s ev u ∧ Crypto.RISCV64.Linked.Replay (program base) t ev w ∧
      ev.length ≤ 8 ∧ SeedAfter base s u d e n st tail ∧ SeedAfter base t w d₂ e₂ n st₂ tail₂ := by
  have left := h.count_run bound
  rw [h.count_pair g] at left
  exact ⟨_,_,_,left,g.count_run bound,by rw [countTrace,PointMul.RISCV64.observations_length]; decide +kernel,h.decrement bound,g.decrement bound⟩

theorem SeedAfter.branch (h : SeedAfter base s t d e n st tail) (high : n = 16 ∨ n = 17) :
    Crypto.RISCV64.Linked.Replay (program base) t (observations (seedPath n) t) (runOps (seedPath n) t) := by
  apply h.active.seed_branch _ h.counter high
  rw [h.pc,afterCount,if_neg (by omega)]

theorem SeedAfter.split_pair {v d₂ e₂ st₂ tail₂}
    (h : SeedAfter base s t d e n st tail) (g : SeedAfter base u v d₂ e₂ n st₂ tail₂) :
    observations (seedPath n) t = observations (seedPath n) v :=
  seed_public n (h.pc.trans g.pc.symm) (h.counter.trans g.counter.symm)

theorem SeedAfter.second (h : SeedAfter base s t d e 17 st tail) (sz : tail.size = 64) :
    let u := runOps (seedPath 17) t
    Refresh base u d e st tail 1 ∧ u.reg 21 = 17 ∧ u.reg 20 = 0 ∧
      Held s u ∧ Stable s.mem u.mem (s.reg 2) 992 := by
  have f := seed_effect t ⟨17,by decide⟩ h.counter
  refine ⟨⟨h.active.control f.frame (h.branch (.inr rfl)),?_,?_,?_,?_⟩,f.count,f.winner.trans h.winner,
    h.held.then_run f.frame.held,?_⟩
  · rw [f.pc,h.pc,BitVec.add_assoc]; rfl
  · rw [f.frame.memory,f.frame.held.stack]; exact h.state
  · rw [f.sep rfl]; rfl
  · rw [f.size rfl,sz]; rfl
  · rw [f.frame.memory]; exact h.stable

theorem SeedAfter.clear (h : SeedAfter base s t d e 16 st tail) :
    let u := runOps (seedPath 16) t
    Active base u d e ∧ u.pc = base + 0x602#64 ∧ u.reg 21 = 16 ∧ u.reg 20 = 0 ∧
      NonceAt u.mem (u.reg 2) st ∧ Held s u ∧ Stable s.mem u.mem (s.reg 2) 992 := by
  have f := seed_effect t ⟨16,by decide⟩ h.counter
  refine ⟨h.active.control f.frame (h.branch (.inl rfl)),?_,f.count,f.winner.trans h.winner,?_,
    h.held.then_run f.frame.held,?_⟩
  · rw [f.pc,h.pc,BitVec.add_assoc]; rfl
  · rw [f.frame.memory,f.frame.held.stack]; exact h.state.forget
  · rw [f.frame.memory]; exact h.stable

theorem Active.erased (h : Active base s d e) (pc : s.pc = base + 0x602#64)
    (count : s.reg 21 = 16) (winner : s.reg 20 = 0) (st0 : NonceAt s.mem (s.reg 2) st) :
    let u := runOps eraseSlots s
    (∃ x y, RoundAt base (loopPC 16) u d e 16 st ⟨false,x,y⟩) ∧ Held s u ∧
      Stable s.mem u.mem (s.reg 2) 992 := by
  have f := erase_effect s
  have update := f.update h.context.scalar.data.shape.space
  have stay : Held s (runOps eraseSlots s) := ⟨f.saved 2,f.saved 25,f.saved 19⟩
  have active : Active base (runOps eraseSlots s) d e := by
    refine ⟨?_,?_⟩
    · apply h.context.transfer _ stay.stack update.outside
      rw [stay.stack,stay.pool]
      exact h.context.scalar.transfer update.outside (linked_window (h.erase pc) h.context.scalar.point.mul.window)
    · rw [stay.stack]
      exact h.frame.keep (fun j hj => update.local_byte j (by omega) (by omega))
  refine ⟨⟨_,_,active,?_,(f.saved 21).trans count,?_,SlotsAt.initial _ _,(f.saved 20).trans winner⟩,
    stay,update.outside⟩
  · rw [f.pc,pc,BitVec.add_assoc]; rfl
  · rw [stay.stack]
    apply MacState.keep st0
    intro j hj
    change j < 121 + 0 at hj
    exact update.local_byte j (by omega) (by omega)

end Crypto.Secp256k1.Sign.RISCV64
