import Proofs.Secp256k1Sign.X86Loop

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
attribute [local irreducible] runOps parentTrace advance

structure SeedCount (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (n : Nat) (st : NonceState) (tail : ByteArray) : Prop where
  active : Active fast os base a s d e
  pc : s.rip = base + 0x467#64
  counter : s.regs.get .r13 = BitVec.ofNat 64 (n+1)
  winner : s.regs.get .r12 = 0
  state : MacState (byteView s.mem) (s.regs.get .rsp) st.key st.value tail

structure SeedAfter (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s t : Cpu) (d e : Fn) (n : Nat) (st : NonceState) (tail : ByteArray) : Prop where
  active : Active fast os base a t d e
  pc : t.rip = base + afterCount n
  counter : t.regs.get .r13 = BitVec.ofNat 64 n
  winner : t.regs.get .r12 = 0
  state : MacState (byteView t.mem) (t.regs.get .rsp) st.key st.value tail
  held : Held s t
  stable : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920

variable {fast os base a d e n st tail} {s t u : Cpu}

theorem SeedCount.count_target (h : SeedCount fast os base a s d e n st tail) : canonical (s.rip + 0x34f#64) = true := by
  rw [h.pc,BitVec.add_assoc]
  exact h.active.exitTarget

theorem SeedCount.count_run (h : SeedCount fast os base a s d e n st tail) (bound : n < 17) :
    Crypto.X86_64.Linked.LinkedReplay (family os base) a s (countTrace s) (countState s) :=
  countControl_replay h.pc h.active.context.scalar.point.code
    h.active.live ⟨n,bound⟩ h.counter h.count_target

theorem SeedCount.counted (h : SeedCount fast os base a s d e n st tail) (bound : n < 17) :
    Counted s (countState s) n :=
  count_effect s ⟨n,bound⟩ h.counter h.active.live h.count_target

theorem SeedCount.count_pair {other d₂ e₂ st₂ tail₂}
    (h : SeedCount fast os base a s d e n st tail) (g : SeedCount fast os base other t d₂ e₂ n st₂ tail₂) :
    countTrace s = countTrace t :=
  count_public (h.pc.trans g.pc.symm) h.active.live g.active.live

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
    (bound : n < 17) (_stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u w ev, Crypto.X86_64.Linked.LinkedReplay (family os base) a s ev u ∧ Crypto.X86_64.Linked.LinkedReplay (family os base) other t ev w ∧
      ev.length ≤ 8 ∧ SeedAfter fast os base a s u d e n st tail ∧ SeedAfter fast os base other t w d₂ e₂ n st₂ tail₂ := by
  have left := h.count_run bound
  rw [h.count_pair g] at left
  exact ⟨_,_,_,left,g.count_run bound,by rw [countTrace,ECDH.X86_64.parent_trace_length]; decide +kernel,h.decrement bound,g.decrement bound⟩

theorem SeedAfter.ready (h : SeedAfter fast os base a s t d e 16 st tail) :
    ∃ x y, RoundAt fast os base a (loopPC 16) t d e 16 st ⟨false,x,y⟩ :=
  ⟨_,_,h.active,h.pc,h.counter,h.state.forget,SlotsAt.initial _ _,h.winner⟩

end Crypto.Secp256k1.Sign.X86_64
