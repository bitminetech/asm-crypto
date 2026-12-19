import Proofs.Secp256k1Sign.RISCVFirstSeed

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
open EthLib.Base.ByteOrder (ofBE)

inductive SeedPath (base : BitVec 64) (s : CPU) (d e : Fn) (tail : ByteArray) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {u v t first middle last}
      (start : FirstPath base s d e tail first u)
      (refresh : RefreshPath base u d e (advance k0 v0 tail 0) tail 1 middle v)
      (count : Crypto.RISCV64.Linked.Replay (program base) v last t) (limit : last.length ≤ 64) :
    SeedPath base s d e tail (first ++ middle ++ last) t

structure NoncePrepared (base : BitVec 64) (s t : CPU) (d e : Fn) (st : NonceState) : Prop where
  ready : ∃ x y, RoundAt base (loopPC 16) t d e 16 st ⟨false,x,y⟩
  held : Held s t
  stable : Stable s.mem t.mem (s.reg 2) 992

variable {base d e st tail events} {s t u v : CPU}

theorem SecondSeed.count (h : SecondSeed base s u d e tail)
    (p : RefreshPath base u d e (advance k0 v0 tail 0) tail 1 events t) :
    SeedCount base t d e 16 (advance (advance k0 v0 tail 0).key (advance k0 v0 tail 0).value tail 1) tail ∧
      Held s t ∧ Stable s.mem t.mem (s.reg 2) 992 := by
  have f := p.result
  exact ⟨⟨f.active,f.pc,f.counter.trans h.counter,f.winner.trans h.winner,f.state⟩,
    h.held.then_run f.held,control_chain h.stable h.held f.stable⟩

theorem SeedCount.prepare {d₂ e₂ st₂ tail₂}
    (h : SeedCount base s d e 16 st tail) (g : SeedCount base t d₂ e₂ 16 st₂ tail₂)
    (stack : s.reg 2 = t.reg 2) :
    ∃ u w ev, Crypto.RISCV64.Linked.Replay (program base) s ev u ∧ Crypto.RISCV64.Linked.Replay (program base) t ev w ∧
      ev.length ≤ 64 ∧ NoncePrepared base s u d e st ∧ NoncePrepared base t w d₂ e₂ st₂ := by
  obtain ⟨y,z,ev,p,q,small,c,b⟩ := h.paired g (by decide) stack
  obtain ⟨l,lp,lc,lw,ls,lh,lk⟩ := c.clear
  obtain ⟨k,kp,kc,kw,ks,kh,kk⟩ := b.clear
  obtain ⟨o,oh,ok⟩ := l.erased lp lc lw ls
  obtain ⟨j,jh,jk⟩ := k.erased kp kc kw ks
  have left := (p.append (c.branch (.inl rfl))).append (l.erase lp)
  have right := (q.append (b.branch (.inl rfl))).append (k.erase kp)
  rw [c.split_pair b,erase_public (lp.trans kp.symm) (lh.stack.trans (stack.trans kh.stack.symm))] at left
  exact ⟨_,_,_,left,right,by
    rw [List.length_append,List.length_append,PointMul.RISCV64.observations_length,PointMul.RISCV64.observations_length]
    exact Nat.add_le_add (Nat.add_le_add small (show (seedPath 16).length ≤ 24 by decide +kernel))
      (show eraseSlots.length ≤ 32 by decide +kernel),⟨o,lh.then_run oh,control_chain lk lh ok⟩,j,kh.then_run jh,control_chain kk kh jk⟩

theorem NoncePrepared.before (h : NoncePrepared base t u d e st) (held : Held s t)
    (stable : Stable s.mem t.mem (s.reg 2) 992) :
    NoncePrepared base s u d e st :=
  ⟨h.ready,held.then_run h.held,control_chain stable held h.stable⟩

theorem SeedStart.seed_pair {d₂ e₂ tail₂} (h : SeedStart base s d e tail)
    (g : SeedStart base t d₂ e₂ tail₂) (stack : s.reg 2 = t.reg 2) :
    ∃ u w ev, SeedPath base s d e tail ev u ∧ SeedPath base t d₂ e₂ tail₂ ev w ∧
      NoncePrepared base s u d e (advance (advance k0 v0 tail 0).key (advance k0 v0 tail 0).value tail 1) ∧
      NoncePrepared base t w d₂ e₂ (advance (advance k0 v0 tail₂ 0).key (advance k0 v0 tail₂ 0).value tail₂ 1) := by
  obtain ⟨y,z,_,p,q,c,b⟩ := h.first_pair g stack
  obtain ⟨l,k,_,m,n⟩ := c.ready.paired b.ready
    (c.held.stack.trans (stack.trans b.held.stack.symm)) (h.size.trans g.size.symm)
  obtain ⟨f,fs,fk⟩ := c.count m
  obtain ⟨j,js,jk⟩ := b.count n
  obtain ⟨u,w,_,o,o',limit,r,r'⟩ := f.prepare j (fs.stack.trans (stack.trans js.stack.symm))
  exact ⟨_,_,_,.run p m o limit,.run q n o' limit,r.before fs fk,r'.before js jk⟩

theorem SeedStart.rfc_pair {d₂ e₂ key hash key₂ hash₂}
    (h : SeedStart base s d e (seedMaterial key hash))
    (g : SeedStart base t d₂ e₂ (seedMaterial key₂ hash₂)) (stack : s.reg 2 = t.reg 2) :
    ∃ u w ev, SeedPath base s d e (seedMaterial key hash) ev u ∧
      SeedPath base t d₂ e₂ (seedMaterial key₂ hash₂) ev w ∧
      NoncePrepared base s u d e (nonceSeed order (ofBE key.toList) hash) ∧
      NoncePrepared base t w d₂ e₂ (nonceSeed order (ofBE key₂.toList) hash₂) := by
  rw [← seeded_eq,← seeded_eq]
  have pair := h.seed_pair g stack
  unfold advance at pair
  exact pair

end Crypto.Secp256k1.Sign.RISCV64
