import Proofs.BlsHashToG2.Packing

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsHashToG2

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.BlsHashToG2Point (Input)

structure Protection (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (sc : BorrowScope) (sp : Address) (d : Nat) : Prop where
  separate : l.scratch.Disjoint l.out
  msgAligned : msg.region.base.toNat % 8 = 0
  dstAligned : dst.region.base.toNat % 8 = 0
  msgSize : msg.size < 2^64
  dstSize : dst.size < 2^64
  msgSeparate : msg.region.Disjoint l.out
  dstSeparate : dst.region.Disjoint l.out
  msgHeld : ∀ p, msg.region.Contains p → sc.shared p
  dstHeld : ∀ p, dst.region.Contains p → sc.shared p
  writes : ∀ p, sc.exclusive p ↔ l.scratch.Contains p ∨
    l.out.Contains p ∨ (stackRegion sp d).Contains p
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p


structure Published (l : Layout) (sc : BorrowScope) (sp : Address) (d : Nat)
    (initial current : Arm64.Memory) (code : Address) : Prop where
  status : code = Crypto.BlsHashToG2.status l.msg l.dst l.scratch.bytes
  sufficient : l.fits → code ≠ 1#64
  insufficient : ¬l.fits → code = 1#64
  result : code = 0#64 → ∃ b, reference l.msg l.dst = .ok b ∧ b.data.toList = fields current l.output
  failure : code ≠ 0#64 → Same initial current l.out
  short : code = 1#64 → Same initial current l.scratch
  header : current.read64 l.scratch.base = initial.read64 l.scratch.base
  frame : ∀ p, sc.protected p → ¬l.work.Contains p → ¬l.out.Contains p →
    ¬(stackRegion sp d).Contains p → current.cells p = initial.cells p

variable {l : Layout} {sc : BorrowScope} {sp code : Address} {d : Nat} {m n o : Arm64.Memory}
  {msg : Input l.child l.msg} {dst : Input l.child l.dst}

theorem same_fields (v : l.Valid) (h : Same n o l.out) : fields o l.output = fields n l.output := by
  have eq (j : Fin 4) : fieldAt o l.output j = fieldAt n l.output j :=
    field_keep v.output (h.sub (chunk_inside v.output j))
  have zero := eq 0
  change (BlsFpNeg.ARM64.readWords o (l.output+0#64)).bytes =
    (BlsFpNeg.ARM64.readWords n (l.output+0#64)).bytes at zero
  rw [BitVec.add_zero] at zero
  unfold fields
  rw [zero]
  exact congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append rfl (congrArg Vector.toList (eq 1)))
      (congrArg Vector.toList (eq 2))) (congrArg Vector.toList (eq 3))

theorem Protection.publish (p : Protection l msg dst sc sp d) (v : Space l sp d)
    (answer : Answer l sp d m n code)
    (same : ∀ q, sc.protected q → n.cells q = o.cells q) :
    Published l sc sp d m o code := by
  have cells : Same n o l.out :=
    fun q hit => (same q (.inr ((p.writes q).mpr (.inr (.inl hit))))).symm
  have scratch : Same n o l.scratch :=
    fun q hit => (same q (.inr ((p.writes q).mpr (.inl hit)))).symm
  refine ⟨answer.status,?_,?_,?_,fun bad => (answer.failure bad).trans cells,
    fun bad => (answer.short bad).trans scratch,?_,?_⟩
  · intro fits
    rw [answer.status]
    exact sufficient fits
  · intro small
    rw [answer.status]
    exact insufficient (Nat.lt_of_not_le small)
  · rw [same_fields v.valid cells]
    exact answer.value
  · have word := scratch.word v.valid.scratch 0 v.valid.header
    simp only [BlsXmd.ARM64.addr,BitVec.add_zero] at word
    exact word.trans (answer.header v)
  · exact fun q held work out stack => (same q held).symm.trans (answer.frame q work out stack)

theorem Published.shared (r : Published l sc sp d m o code) (p : Protection l msg dst sc sp d)
    (v : l.Valid) (q : Address) (h : sc.shared q) : o.cells q = m.cells q := by
  have no := mt (p.writes q).mpr (p.distinct q h)
  exact r.frame q (.inl h) (fun a => no (.inl (v.inside q a))) (fun a => no (.inr (.inl a)))
    (fun a => no (.inr (.inr a)))

#print axioms same_fields
#print axioms Protection.publish
#print axioms Published.shared

end Crypto.BlsHashToG2
