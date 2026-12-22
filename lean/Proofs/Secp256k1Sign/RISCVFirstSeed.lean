import Proofs.Secp256k1Sign.RISCVSeedCount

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

structure SeedStart (base : BitVec 64) (s : CPU) (d e : Fn) (tail : ByteArray) : Prop where
  active : Active base s d e
  pc : s.pc = base + 0x586#64
  state : MacState s.mem (s.reg 2) k0 v0 tail
  size : tail.size = 64

structure SeedHeader (base : BitVec 64) (s : CPU) (d e : Fn) (tail : ByteArray) : Prop where
  active : Active base s d e
  pc : s.pc = base + 0x586#64
  state : MacState s.mem (s.reg 2) k0 v0 tail
  size : tail.size = 64

def headerState (s : CPU) := runOps seedControl s
def headerTrace (s : CPU) := observations seedControl s

structure SecondSeed (base : BitVec 64) (s t : CPU) (d e : Fn) (tail : ByteArray) : Prop where
  ready : Refresh base t d e (advance k0 v0 tail 0) tail 1
  counter : t.reg 21 = 17
  winner : t.reg 20 = 0
  held : Held s t
  stable : Stable s.mem t.mem (s.reg 2) 992

variable {base d e tail events} {s t u : CPU}

theorem SeedHeader.run (h : SeedHeader base s d e tail) :
    Crypto.RISCV64.Linked.Replay (program base) s (headerTrace s) (headerState s) :=
  seedControl_replay h.pc h.active.context.scalar.point.code h.active.context.scalar.point.exec

theorem SeedHeader.pair {d₂ e₂ tail₂} (h : SeedHeader base s d e tail)
    (g : SeedHeader base t d₂ e₂ tail₂) (_stack : s.reg 2 = t.reg 2) :
    headerTrace s = headerTrace t :=
  header_public true (h.pc.trans g.pc.symm)

theorem SeedHeader.ready (h : SeedHeader base s d e tail) :
    let t := headerState s
    Refresh base t d e ⟨k0,v0⟩ tail 0 ∧ t.reg 21 = 18 ∧ t.reg 20 = 0 ∧
      Held s t ∧ Stable s.mem t.mem (s.reg 2) 992 := by
  have f : Header s (headerState s) true := header_effect s true
  refine ⟨⟨h.active.control f.frame h.run,?_,?_,?_,?_⟩,f.count,f.winner,f.frame.held,?_⟩
  · rw [f.pc,h.pc,BitVec.add_assoc]; rfl
  · rw [f.frame.held.stack,f.frame.memory]; exact h.state
  · rw [f.sep]; rfl
  · rw [f.size,h.size]; rfl
  · rw [f.frame.memory]; exact Stable.refl _ _ _

inductive FirstPath (base : BitVec 64) (s : CPU) (d e : Fn) (tail : ByteArray) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {t u first middle last}
      (head : Crypto.RISCV64.Linked.Replay (program base) s first (headerState s))
      (refresh : RefreshPath base (headerState s) d e ⟨k0,v0⟩ tail 0 middle t)
      (count : Crypto.RISCV64.Linked.Replay (program base) t last u) (front : first.length ≤ 32) (back : last.length ≤ 32) :
    FirstPath base s d e tail (first ++ middle ++ last) u

theorem SeedStart.header (h : SeedStart base s d e tail) :
    SeedHeader base s d e tail := ⟨h.active,h.pc,h.state,h.size⟩

theorem SeedStart.count (h : SeedStart base s d e tail)
    (p : RefreshPath base (headerState s) d e ⟨k0,v0⟩ tail 0 events t) :
    SeedCount base t d e 17 (advance k0 v0 tail 0) tail ∧ Held s t ∧ Stable s.mem t.mem (s.reg 2) 992 := by
  obtain ⟨_,cnt,win,held,same⟩ := h.header.ready
  have f := p.result
  exact ⟨⟨f.active,f.pc,f.counter.trans cnt,f.winner.trans win,f.state⟩,
    held.then_run f.held,control_chain same held f.stable⟩

theorem SeedStart.finish_first {v} (h : SeedStart base s d e tail)
    (l : Held s t) (stable : Stable s.mem t.mem (s.reg 2) 992)
    (f : SeedAfter base t v d e 17 (advance k0 v0 tail 0) tail) :
    SecondSeed base s (runOps (seedPath 17) v) d e tail := by
  obtain ⟨ready,count,win,held,same⟩ := f.second h.size
  exact ⟨ready,count,win,l.then_run held,control_chain stable l same⟩

theorem SeedStart.first_pair {d₂ e₂ tail₂} (h : SeedStart base s d e tail)
    (g : SeedStart base t d₂ e₂ tail₂) (stack : s.reg 2 = t.reg 2) :
    ∃ u w ev, FirstPath base s d e tail ev u ∧ FirstPath base t d₂ e₂ tail₂ ev w ∧
      SecondSeed base s u d e tail ∧ SecondSeed base t w d₂ e₂ tail₂ := by
  obtain ⟨l,_,_,lh,_⟩ := h.header.ready
  obtain ⟨k,_,_,kh,_⟩ := g.header.ready
  obtain ⟨u,w,ev,p,q⟩ := l.paired k (lh.stack.trans (stack.trans kh.stack.symm)) (h.size.trans g.size.symm)
  obtain ⟨c,cs,ck⟩ := h.count p
  obtain ⟨b,bs,bk⟩ := g.count q
  obtain ⟨y,z,ct,a,a',small,f,f'⟩ := c.paired b (by decide) (cs.stack.trans (stack.trans bs.stack.symm))
  have left := h.header.run
  have last := a.append (f.branch (.inr rfl))
  rw [h.header.pair g.header stack] at left
  rw [f.split_pair f'] at last
  have headSize : (headerTrace t).length ≤ 32 := by rw [headerTrace,PointMul.RISCV64.observations_length]; decide +kernel
  have tailSize : (ct ++ observations (seedPath 17) z).length ≤ 32 := by
    rw [List.length_append,PointMul.RISCV64.observations_length]
    exact Nat.add_le_add small (show (seedPath 17).length ≤ 24 by decide +kernel)
  exact ⟨_,_,_,.run left p last headSize tailSize,.run g.header.run q (a'.append (f'.branch (.inr rfl))) headSize tailSize,
    h.finish_first cs ck f,g.finish_first bs bk f'⟩

end Crypto.Secp256k1.Sign.RISCV64
