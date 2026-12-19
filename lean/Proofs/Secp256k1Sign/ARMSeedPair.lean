import Proofs.Secp256k1Sign.ARMFirstSeed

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
attribute [local irreducible] runDecoded decodedEvents advance
open EthLib.Base.ByteOrder (ofBE)

inductive SeedPath (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (fpcr : BitVec 32) (s : State) (d e : Fn) (tail : ByteArray) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {u v t first middle last}
      (start : FirstPath fast os base a fpcr s d e tail first u)
      (refresh : RefreshPath fast os base a fpcr u d e (advance k0 v0 tail 0) tail 1 middle v)
      (count : Crypto.ARM64.Linked.LinkedExecution (program os base) v last t) (limit : last.length ≤ 64) :
    SeedPath fast os base a fpcr s d e tail (first ++ middle ++ last) t

structure NoncePrepared (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s t : State) (d e : Fn) (st : NonceState) : Prop where
  ready : ∃ x y, RoundAt fast os base a (loopPC 16) t d e 16 st ⟨false,x,y⟩
  held : Held s t
  stable : Stable s.mem t.mem (s.sp) 928

variable {fast os base a fpcr d e st tail events} {s t u v : State}

theorem SecondSeed.count (h : SecondSeed fast os base a s u d e tail)
    (p : RefreshPath fast os base a fpcr u d e (advance k0 v0 tail 0) tail 1 events t) :
    SeedCount fast os base a t d e 16 (advance (advance k0 v0 tail 0).key (advance k0 v0 tail 0).value tail 1) tail ∧
      Held s t ∧ Stable s.mem t.mem (s.sp) 928 := by
  have f := p.result
  exact ⟨⟨f.active,f.pc,f.counter.trans h.counter,f.winner.trans h.winner,f.state⟩,
    h.held.then_run f.held,control_chain h.stable h.held f.stable⟩

theorem SeedCount.prepare {other d₂ e₂ st₂ tail₂}
    (h : SeedCount fast os base a s d e 16 st tail) (g : SeedCount fast os base other t d₂ e₂ 16 st₂ tail₂)
    (stack : s.sp = t.sp) :
    ∃ u w ev, Crypto.ARM64.Linked.LinkedExecution (program os base) s ev u ∧ Crypto.ARM64.Linked.LinkedExecution (program os base) t ev w ∧
      ev.length ≤ 64 ∧ NoncePrepared fast os base a s u d e st ∧ NoncePrepared fast os base other t w d₂ e₂ st₂ := by
  obtain ⟨y,z,ev,p,q,small,c,b⟩ := h.paired g (by decide) stack
  exact ⟨_,_,_,p,q,by omega,⟨c.ready,c.held,c.stable⟩,b.ready,b.held,b.stable⟩

theorem NoncePrepared.before (h : NoncePrepared fast os base a t u d e st) (held : Held s t)
    (stable : Stable s.mem t.mem (s.sp) 928) :
    NoncePrepared fast os base a s u d e st :=
  ⟨h.ready,held.then_run h.held,control_chain stable held h.stable⟩

theorem SeedStart.seed_pair (fpcr fp₂ : BitVec 32) {other d₂ e₂ tail₂} (h : SeedStart fast os base a s d e tail)
    (g : SeedStart fast os base other t d₂ e₂ tail₂) (stack : s.sp = t.sp) :
    ∃ u w ev, SeedPath fast os base a fpcr s d e tail ev u ∧ SeedPath fast os base other fp₂ t d₂ e₂ tail₂ ev w ∧
      NoncePrepared fast os base a s u d e (advance (advance k0 v0 tail 0).key (advance k0 v0 tail 0).value tail 1) ∧
      NoncePrepared fast os base other t w d₂ e₂ (advance (advance k0 v0 tail₂ 0).key (advance k0 v0 tail₂ 0).value tail₂ 1) := by
  obtain ⟨y,z,_,p,q,c,b⟩ := h.first_pair fpcr fp₂ g stack
  obtain ⟨l,k,_,m,n⟩ := c.ready.paired fpcr fp₂ b.ready
    (c.held.stack.trans (stack.trans b.held.stack.symm)) (h.size.trans g.size.symm)
  obtain ⟨f,fs,fk⟩ := c.count m
  obtain ⟨j,js,jk⟩ := b.count n
  obtain ⟨u,w,_,o,o',limit,r,r'⟩ := f.prepare j (fs.stack.trans (stack.trans js.stack.symm))
  exact ⟨_,_,_,.run p m o limit,.run q n o' limit,r.before fs fk,r'.before js jk⟩

theorem SeedStart.rfc_pair (fpcr fp₂ : BitVec 32) {other d₂ e₂ key hash key₂ hash₂}
    (h : SeedStart fast os base a s d e (seedMaterial key hash))
    (g : SeedStart fast os base other t d₂ e₂ (seedMaterial key₂ hash₂)) (stack : s.sp = t.sp) :
    ∃ u w ev, SeedPath fast os base a fpcr s d e (seedMaterial key hash) ev u ∧
      SeedPath fast os base other fp₂ t d₂ e₂ (seedMaterial key₂ hash₂) ev w ∧
      NoncePrepared fast os base a s u d e (nonceSeed order (ofBE key.toList) hash) ∧
      NoncePrepared fast os base other t w d₂ e₂ (nonceSeed order (ofBE key₂.toList) hash₂) := by
  rw [← seeded_eq,← seeded_eq]
  have pair := h.seed_pair fpcr fp₂ g stack
  unfold advance at pair
  exact pair

end Crypto.Secp256k1.Sign.ARM64
