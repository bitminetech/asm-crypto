import Proofs.Ed25519Verify.X86MulCursor

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)

def stackPoint (s : Cpu) (off : Nat) : PointBytes :=
  pointAt s (s.regs.get .rsp + BitVec.ofNat 64 off)

theorem transport_mul {input₁ input₂ out : PointBytes} {scalar₁ scalar₂ : PointEncode.Encoding}
    (f₁ : WellFormed input₁) (f₂ : WellFormed input₂) (same : input₁ = input₂) (scalar : scalar₁ = scalar₂)
    (h : PointMul.Result scalar₁ input₁ out f₁) : PointMul.Result scalar₂ input₂ out f₂ := by
  subst input₂
  subst scalar₂
  exact h

structure BothProducts {profile base scope root s seen} (a : EntryInput profile base scope root)
    (f : WellFormed (stackPoint s 0)) (next : List Event) (out : Cpu) : Prop where
  cursor : Cursor base root scope (seen ++ next) out VectorBlock.zero.offset
  baseProduct : PointMul.Result (signatureS root) PublicKey.basePointBytes (stackPoint out 128)
    PublicKey.basePointBytes_formed
  keyProduct : PointMul.Result (reducedDigest a) (stackPoint s 0) (stackPoint out 256) f

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
attribute [local irreducible] pointAt fieldAt PointMul.Result in
theorem EntryInput.multiplyBoth {profile base scope root other s t seen}
    (a : EntryInput profile base scope root) (b : EntryInput profile base scope other)
    (l : Cursor base root scope seen s Stage.baseMul.start) (r : Cursor base other scope seen t Stage.baseMul.start)
    (la : WellFormed (stackPoint s 0)) (rb : WellFormed (stackPoint t 0))
    (ld : fieldAt s (s.regs.get .rsp + 448#64) = reducedDigest a)
    (rd : fieldAt t (t.regs.get .rsp + 448#64) = reducedDigest b)
    (sp : root.regs.get .rsp = other.regs.get .rsp) (sig : root.regs.get .rdx = other.regs.get .rdx) :
    ∃ s' t' next, @BothProducts profile base scope root s seen a la next s' ∧
      @BothProducts profile base scope other t seen b rb next t' ∧ next.length ≤ 1757390 := by
  have lBase := a.mulBasePoint l
  have rBase := b.mulBasePoint r
  let lf := lBase.symm ▸ PublicKey.basePointBytes_formed
  let rf := rBase.symm ▸ PublicKey.basePointBytes_formed
  obtain ⟨s₁, t₁, e₁, leftBase, rightBase, cost₁⟩ := EntryInput.multiplyCursor .basePoint a b l r lf rf sp sig
  have keyReady {root before out} {c : EntryInput profile base scope root}
      {cursor : Cursor base root scope seen before Stage.baseMul.start}
      {formed : WellFormed (pointAt (Stage.baseMul.entry before) (MultiplySlot.basePoint.source base before).base)}
      (done : MulCursorResult c .basePoint cursor formed e₁ out) :
      pointAt (Stage.keyMul.entry out) (MultiplySlot.publicKey.source base out).base = stackPoint before 0 := by
    have mem := done.keepsSlice 1176 128 (by decide) (by decide) (by
      intro p both
      exact regionSlices_disjoint _ 1176 128 1304 128 c.frameValid (by decide) (by change _ ≤ 1840; decide) p both.symm)
    have unchanged := c.keepsPoint cursor.regs done.cursor.regs 0 (by decide) mem
    exact (c.mulKeyPoint done.cursor).trans (by simpa only [stackPoint, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using unchanged)
  have keyL := keyReady leftBase
  have keyR := keyReady rightBase
  let lk := keyL.symm ▸ la
  let rk := keyR.symm ▸ rb
  obtain ⟨s₂, t₂, e₂, leftKey, rightKey, cost₂⟩ :=
    EntryInput.multiplyCursor .publicKey a b leftBase.cursor rightBase.cursor lk rk sp sig
  have consume {root before mid out} {c : EntryInput profile base scope root}
      {cursor : Cursor base root scope seen before Stage.baseMul.start}
      {formed : WellFormed (pointAt (Stage.baseMul.entry before) (MultiplySlot.basePoint.source base before).base)}
      (first : MulCursorResult c .basePoint cursor formed e₁ mid)
      (original : WellFormed (stackPoint before 0))
      (challenge : fieldAt before (before.regs.get .rsp + 448#64) = reducedDigest c)
      (second : MulCursorResult c .publicKey first.cursor ((keyReady first).symm ▸ original) e₂ out) :
      @BothProducts profile base scope root before seen c original (e₁ ++ e₂) out := by
    have mem := first.keepsSlice 1624 32 (by decide) (by decide)
      (regionSlices_disjoint _ 1304 128 1624 32 c.frameValid (by decide) (by change _ ≤ 1840; decide))
    have scalarEq := (c.mulScalar .publicKey first.cursor).trans
      ((c.keepsField cursor.regs first.cursor.regs 448 (by decide) mem).trans challenge)
    have mem := second.keepsSlice 1304 128 (by decide) (by decide) (by
      intro p both
      exact regionSlices_disjoint _ 1304 128 1432 128 c.frameValid (by decide) (by change _ ≤ 1840; decide) p both.symm)
    have kept := c.keepsPoint first.cursor.regs second.cursor.regs 128 (by decide) mem
    have math₁ := transport_mul _ PublicKey.basePointBytes_formed (c.mulBasePoint cursor)
      (c.mulScalar .basePoint cursor) first.math
    have math₂ := transport_mul _ original (keyReady first) scalarEq second.math
    have asWritten : mulResultPoint .basePoint mid = stackPoint mid 128 := rfl
    have keptPoint : stackPoint out 128 = stackPoint mid 128 := kept
    rw [asWritten, ← keptPoint] at math₁
    exact ⟨(List.append_assoc seen e₁ e₂) ▸ second.cursor, math₁, math₂⟩
  refine ⟨_, _, _, consume leftBase la ld leftKey, consume rightBase rb rd rightKey, ?_⟩
  rw [List.length_append]
  omega

end Crypto.Ed25519.Verify.X86_64
