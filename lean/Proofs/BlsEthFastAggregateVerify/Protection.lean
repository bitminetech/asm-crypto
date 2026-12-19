import Proofs.BlsEthFastAggregateVerify.Answer

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000
namespace Crypto.BlsEthFastAggregateVerify

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsCoreVerify (wire)
open Crypto.BlsFastVerify (Effect)
open Crypto.BlsXmd.ARM64 (Same)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {l : Layout} {msg : Input l.child.hash l.msg} {dst : Input l.child.hash DST}
  {k j : Stack} {m n o : Arm64.Memory} {sc : BorrowScope} {code : Address}

structure Protection (l : Layout) (msg : Input l.child.hash l.msg) (dst : Input l.child.hash EthLib.Cryptography.Bls.Signatures.DST)
    (sc : BorrowScope) (k : Stack) : Prop where
  separate : l.scratch.Disjoint l.out
  msgAligned : msg.region.base.toNat % 8 = 0
  dstAligned : dst.region.base.toNat % 8 = 0
  msgSize : msg.size < 2^64
  dstSize : dst.size < 2^64
  msgSeparate : msg.region.Disjoint l.out
  dstSeparate : dst.region.Disjoint l.out
  keyHeld : ∀ p, l.pk.Contains p → sc.shared p
  sigHeld : ∀ p, l.sig.Contains p → sc.shared p
  msgHeld : ∀ p, msg.region.Contains p → sc.shared p
  dstHeld : ∀ p, dst.region.Contains p → sc.shared p
  writes : ∀ p, sc.exclusive p ↔ l.scratch.Contains p ∨
    l.out.Contains p ∨ k.full.Contains p
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p




structure Post (l : Layout) (sc : BorrowScope) (k : Stack)
    (m n : Arm64.Memory) (code : Address) : Prop where
  status : code = Crypto.BlsEthFastAggregateVerify.status l.msg l.scratch.bytes
  sufficient : l.fits → code = 0
  insufficient : ¬l.fits → code = 1
  result : n.read64 l.output = Crypto.BlsEthFastAggregateVerify.result (l.keys.keys m) l.msg
    (wire (l.child.core k) m) l.scratch.bytes (m.read64 l.output)
  ethlib : code = 0 → n.read64 l.output =
    if EthLib.Cryptography.Bls.Signatures.ethFastAggregateVerify (l.keys.keys m).toArray l.msg (wire (l.child.core k) m) then 1 else 0
  failure : code ≠ 0 → Same m n l.out ∧ Same m n l.scratch
  header : n.read64 l.scratch.base = m.read64 l.scratch.base
  frame : ∀ p, sc.protected p → ¬l.work.Contains p → ¬l.out.Contains p →
    ¬k.full.Contains p → n.cells p = m.cells p

theorem Protection.publish (p : Protection l msg dst sc k) (v : Space l k msg dst)
    (a : Answer l k m n code) (same : ∀ q, sc.protected q → n.cells q = o.cells q) :
    Post l sc k m o code := by
  have cells : Same n o l.out :=
    fun q hit => (same q (.inr ((p.writes q).mpr (.inr (.inl hit))))).symm
  have scratch : Same n o l.scratch :=
    fun q hit => (same q (.inr ((p.writes q).mpr (.inl hit)))).symm
  have short (h : ¬l.fits) : code = 1 := by rw [a.status,status,if_pos (Nat.lt_of_not_le h)]
  have value := (BlsPairingCheck.keep_word cells v.valid.output).trans a.result
  refine ⟨a.status,?_,short,value,?_,?_,?_,?_⟩
  · intro fit
    rw [a.status,status,if_neg (Nat.not_lt_of_le fit)]
  · intro ok
    have fit : l.fits := by
      by_contra bad
      have := ok.symm.trans (short bad)
      contradiction
    rw [value,result,if_neg (Nat.not_lt_of_le fit)]
    rfl
  · intro bad
    exact ⟨fun q x => (cells q x).trans ((a.failure bad).outside q (fun y => v.out q ⟨y,x⟩)),
      fun q x => (scratch q x).trans ((a.failure bad).outside q (fun y => v.work q ⟨y,x⟩))⟩
  · have hv : (⟨l.scratch.base,8⟩ : Region).Valid := by
      have sv := v.valid.scratch
      have size := v.valid.header
      unfold Region.Valid at *
      change l.scratch.base.toNat + 8 ≤ 2^64
      omega
    apply BlsPairingCheck.keep_word _ hv
    intro q hit
    have inside : l.scratch.Contains q :=
      ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left v.valid.header _)⟩
    exact (scratch q inside).trans (a.effect.frame q
      (fun w => v.valid.header_away q ⟨hit,w⟩) (fun w => p.separate q ⟨inside,w⟩)
      (fun s => v.work q ⟨s,inside⟩))
  · intro q held w out stack
    exact (same q held).symm.trans (a.effect.frame q w out stack)

#print axioms Protection.publish

end Crypto.BlsEthFastAggregateVerify
