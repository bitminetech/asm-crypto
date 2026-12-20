import Proofs.BlsFastAggregateVerifyCached.Answer

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsCoreVerifyPoint (wire)
open Crypto.BlsFastAggregateVerify (status)
open Crypto.BlsXmd.ARM64 (Same)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST} {k : Stack}
  {m n o : Arm64.Memory} {sc : BorrowScope} {code : Address}

def Table.warm (t : Table) (m : Arm64.Memory) :=
  Warm (t.keyAt m) t.indices t.count (t.entryAt m)

/-- A warm call can share all selected entries. Unselected entries are
    outside the borrow, so a concurrent fill of a disjoint range is permitted. -/
structure Protection (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (sc : BorrowScope) (k : Stack) (m : Arm64.Memory) : Prop where
  msgAligned : msg.region.base.toNat % 8 = 0
  dstAligned : dst.region.base.toNat % 8 = 0
  msgSize : msg.size < 2^64
  dstSize : dst.size < 2^64
  keyHeld : ∀ p, l.table.selectedKey p → sc.shared p
  listHeld : ∀ p, l.table.list.Contains p → sc.shared p
  headerHeld : ∀ p, l.table.header.Contains p → sc.shared p
  cacheHeld : ∀ p, l.table.visited p → sc.protected p
  sigHeld : ∀ p, l.sig.Contains p → sc.shared p
  msgHeld : ∀ p, msg.region.Contains p → sc.shared p
  dstHeld : ∀ p, dst.region.Contains p → sc.shared p
  writes : ∀ p, sc.exclusive p ↔ l.scratch.Contains p ∨ l.out.Contains p ∨
    k.full.Contains p ∨ (l.table.visited p ∧ ¬l.table.warm m)
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p

theorem Protection.miss (p : Protection l msg dst sc k m) {i : Nat} (h : l.table.reads i)
    (miss : ¬(l.table.entryAt m i).hit (l.table.keyAt m i)) :
    ∀ q, (l.table.slot i).Contains q → sc.exclusive q :=
  fun q x => (p.writes q).mpr (.inr (.inr (.inr ⟨⟨i,h,x⟩,fun w => miss (w i h.1 h.2)⟩)))

theorem Protection.shared (p : Protection l msg dst sc k m) (warm : l.table.warm m)
    (v : Space l k msg dst) : ∀ q, l.table.visited q → sc.shared q := by
  intro q selected
  rcases p.cacheHeld q selected with yes|write
  · exact yes
  obtain ⟨i,hi,x⟩ := selected
  have here := v.valid.table.slot_inside hi.2 q x
  rcases (p.writes q).mp write with s|o|f|u
  · exact False.elim (v.valid.cacheScratch q ⟨here,s⟩)
  · exact False.elim (v.valid.cacheOut q ⟨here,o⟩)
  · exact False.elim (v.cache q ⟨f,here⟩)
  · exact False.elim (u.2 warm)

structure Post (l : Layout) (sc : BorrowScope) (k : Stack)
    (m n : Arm64.Memory) (code : Address) : Prop where
  status : code = Crypto.BlsFastAggregateVerify.status l.msg l.scratch.bytes
  sufficient : l.fits → code = 0
  insufficient : ¬l.fits → code = 1
  result : n.read64 l.output = l.expected k m
  ethlib : code = 0 → n.read64 l.output =
    if reference (l.table.keyAt m) l.table.indices l.table.count l.msg (wire (l.core k) m) then 1 else 0
  slots : ∀ i, l.table.reads i → l.table.entryAt n i = l.after m i
  valid : ∀ i, l.table.reads i → (l.table.entryAt n i).Valid
  failure : code ≠ 0 → ∀ p, sc.protected p → ¬k.full.Contains p → n.cells p = m.cells p
  header : n.read64 l.scratch.base = m.read64 l.scratch.base
  frame : ∀ p, sc.protected p → ¬k.full.Contains p → ¬l.table.visited p →
    ¬l.out.Contains p → ¬l.work.Contains p → n.cells p = m.cells p

theorem Protection.publish (p : Protection l msg dst sc k m) (v : Space l k msg dst)
    (valid : ValidCache l.table.count (l.table.entryAt m))
    (a : Answer l k m n code) (same : ∀ q, sc.protected q → n.cells q = o.cells q) :
    Post l sc k m o code := by
  have cells : Same n o l.out :=
    fun q hit => (same q (.inr ((p.writes q).mpr (.inr (.inl hit))))).symm
  have short (h : ¬l.fits) : code = 1 := by rw [a.status,status,if_pos (Nat.lt_of_not_le h)]
  have value := (BlsPairingCheck.keep_word cells v.valid.output).trans a.result
  have slot (i : Nat) (hi : l.table.reads i) : l.table.entryAt o i = l.after m i :=
    (v.valid.table.entry_eq hi.2 (m := o) (n := n)
      (fun q x => (same q (p.cacheHeld q ⟨i,hi,x⟩)).symm)).trans (a.slots i hi.2)
  refine ⟨a.status,?_,short,value,?_,slot,?_,?_,?_,?_⟩
  · intro fit
    rw [a.status,status,if_neg (Nat.not_lt_of_le fit)]
  · intro ok
    have fit : l.fits := by
      by_contra bad
      have := ok.symm.trans (short bad)
      contradiction
    rw [value,Layout.expected,result,if_neg (Nat.not_lt_of_le fit)]
  · intro i hi
    rw [slot i hi]
    exact Layout.after_valid valid i hi.2
  · exact fun bad q held away => (same q held).symm.trans ((a.failure bad).outside q away)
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
    apply (same q (.inr ((p.writes q).mpr (.inl inside)))).symm.trans
    exact a.effect.frame q (fun x => v.work q ⟨x,inside⟩)
      (fun ⟨i,hi,x⟩ => v.valid.cacheScratch q ⟨v.valid.table.slot_inside hi.2 q x,inside⟩)
      (fun x => v.valid.separate q ⟨inside,x⟩) (fun x => v.valid.header_away q ⟨hit,x⟩)
  · exact fun q held stack sel out work => (same q held).symm.trans (a.effect.frame q stack sel out work)

#print axioms Protection.miss
#print axioms Protection.shared
#print axioms Protection.publish

end Crypto.BlsFastAggregateVerifyCached
