import Proofs.Ed25519Verify.X86NegateCursor
import Proofs.Ed25519Verify.X86BothMul
import Proofs.Ed25519Verify.X86EarlyPair

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.Ed25519.PointEncode (coordinate)
open Native (vectorRun vectorTrace)

theorem EntryInput.keepsVectorField {profile base scope root s seen}
    (a : EntryInput profile base scope root) (b : VectorBlock)
    (cursor : Cursor base root scope seen s b.offset) (off : Nat)
    (fit : 1176+off+32 ≤ 1840)
    (apart : (regionSlice (frame root) (1176+b.area.1) b.area.2).Disjoint
      (regionSlice (frame root) (1176+off) 32)) :
    fieldAt (vectorRun b.code s) ((vectorRun b.code s).regs.get .rsp + BitVec.ofNat 64 off) =
      fieldAt s (s.regs.get .rsp + BitVec.ofNat 64 off) := by
  have result := a.runVector b cursor
  exact a.keepsField cursor.regs result.1.regs off fit (fun p h => result.2 p (fun k => apart p ⟨k,h⟩))

theorem NegationCursor.keepsField {profile base scope root s seen out events slot}
    (a : EntryInput profile base scope root) (c : OuterRegisters root s)
    (r : @NegationCursor base root scope seen s slot events out)
    (off : Nat) (away : 32 ≤ off) (fit : 1176+off+32 ≤ 1840) :
    fieldAt out (out.regs.get .rsp + BitVec.ofNat 64 off) =
      fieldAt s (s.regs.get .rsp + BitVec.ofNat 64 off) :=
  a.keepsField c r.cursor.regs off fit (fun p h => r.outside p
    (fun k => regionSlices_disjoint _ 1168 8 (1176+off) 32 a.frameValid (by omega) fit p ⟨k,h⟩)
    (fun k => regionSlices_disjoint _ 1176 32 (1176+off) 32 a.frameValid (by omega) fit p ⟨k,h⟩))

theorem EntryInput.zeroReady {profile base scope root s seen} (a : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s VectorBlock.zero.offset) :
    let out := vectorRun VectorBlock.zero.code s
    fieldAt out (out.regs.get .rsp + 576#64) = zeroEncoding := by
  have same := (a.runVector .zero cursor).1.regs.stack.trans cursor.regs.stack.symm
  dsimp only
  rw [same]
  exact zero_field s

theorem EntryInput.copyReady {profile base scope root s seen} (a : EntryInput profile base scope root)
    (block : VectorBlock) (cursor : Cursor base root scope seen s block.offset)
    (which : block = .copyX ∨ block = .copyT) :
    let out := vectorRun block.code s
    let off : Val := if block = .copyX then 256 else 352
    fieldAt out (out.regs.get .rsp + off) = fieldAt s (s.regs.get .rsp) := by
  have same := (a.runVector block cursor).1.regs.stack.trans cursor.regs.stack.symm
  dsimp only
  rw [same]
  exact copied_field s block which

structure NegatedPoint {base root scope s seen} (events : List Event) (out : Cpu) : Prop where
  cursor : Cursor base root scope (seen ++ events) out Stage.add.start
  basePoint : stackPoint out 128 = stackPoint s 128
  x : coordinate (stackPoint out 256) 0 = Sub.reference zeroEncoding (coordinate (stackPoint s 256) 0)
  y : coordinate (stackPoint out 256) 1 = coordinate (stackPoint s 256) 1
  z : coordinate (stackPoint out 256) 2 = coordinate (stackPoint s 256) 2
  t : coordinate (stackPoint out 256) 3 = Sub.reference zeroEncoding (coordinate (stackPoint s 256) 3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
attribute [local irreducible] fieldAt PointAdd.X86_64.pointAt Sub.reference in
theorem EntryInput.negateBoth {profile base scope root other s t seen}
    (a : EntryInput profile base scope root) (b : EntryInput profile base scope other)
    (l : Cursor base root scope seen s VectorBlock.zero.offset) (r : Cursor base other scope seen t VectorBlock.zero.offset)
    (pub : SamePublic a b) :
    ∃ s' t' next, @NegatedPoint base root scope s seen next s' ∧
      @NegatedPoint base other scope t seen next t' ∧ next.length ≤ 66 := by
  let q := vectorRun VectorBlock.zero.code s
  let q' := vectorRun VectorBlock.zero.code t
  let ez := vectorTrace VectorBlock.zero.code s.rip s.regs
  have z := a.vectorPair .zero b l r pub.stack pub.signature pub.key
  obtain ⟨x, x', ex, lx, rx, costX⟩ := EntryInput.negateCursor .x a b z.1 z.2 pub.stack
  let u := vectorRun VectorBlock.copyX.code x
  let u' := vectorRun VectorBlock.copyX.code x'
  let ec := vectorTrace VectorBlock.copyX.code x.rip x.regs
  have copies := a.vectorPair .copyX b lx.cursor rx.cursor pub.stack pub.signature pub.key
  obtain ⟨n, n', en, ln, rn, costN⟩ := EntryInput.negateCursor .t a b copies.1 copies.2 pub.stack
  let et := vectorTrace VectorBlock.copyT.code n.rip n.regs
  have close := a.vectorPair .copyT b ln.cursor rn.cursor pub.stack pub.signature pub.key
  have consume {root before q x u n out} (c : EntryInput profile base scope root)
      (start : Cursor base root scope seen before VectorBlock.zero.offset)
      (zero : q = vectorRun VectorBlock.zero.code before)
      (rootZero : Cursor base root scope (seen ++ ez) q Stage.negateX.start)
      (first : @NegationCursor base root scope (seen ++ ez) q .x ex x)
      (copyX : u = vectorRun VectorBlock.copyX.code x)
      (middle : Cursor base root scope ((seen ++ ez ++ ex) ++ ec) u Stage.negateT.start)
      (last : @NegationCursor base root scope ((seen ++ ez ++ ex) ++ ec) u .t en n)
      (copyT : out = vectorRun VectorBlock.copyT.code n)
      (final : Cursor base root scope ((((seen ++ ez) ++ ex) ++ ec) ++ en ++ et) out Stage.add.start) :
      @NegatedPoint base root scope before seen ((((ez ++ ex) ++ ec) ++ en) ++ et) out := by
    subst q; subst u; subst out
    have vectorKeep {state trace} (block : VectorBlock) (cr : Cursor base root scope trace state block.offset)
        (off : Nat) (fit : 1176+off+32 ≤ 1840)
        (apart : 1176+block.area.1+block.area.2 ≤ 1176+off ∨ 1176+off+32 ≤ 1176+block.area.1) :=
      c.keepsVectorField block cr off fit (by
        rcases apart with lo | hi
        · exact regionSlices_disjoint _ _ _ _ _ c.frameValid lo fit
        · intro p both
          exact regionSlices_disjoint _ _ _ _ _ c.frameValid hi (by change _ ≤ 1840; have := block.areaBound; omega) p both.symm)
    have noCopy (off : Nat) (fit : 1176+off+32 ≤ 1840) (lo : 32 ≤ off)
        (z : off+32 ≤ 576 ∨ 608 ≤ off)
        (x : off+32 ≤ 256 ∨ 288 ≤ off)
        (t : off+32 ≤ 352 ∨ 384 ≤ off) :
        fieldAt (vectorRun VectorBlock.copyT.code n) ((vectorRun VectorBlock.copyT.code n).regs.get .rsp +
          BitVec.ofNat 64 off) = fieldAt before (before.regs.get .rsp + BitVec.ofNat 64 off) :=
      (vectorKeep .copyT last.cursor off fit (by simp only [VectorBlock.area]; omega)).trans
      ((last.keepsField c middle.regs off lo fit).trans
      ((vectorKeep .copyX first.cursor off fit (by simp only [VectorBlock.area]; omega)).trans
      ((first.keepsField c rootZero.regs off lo fit).trans
      (vectorKeep .zero start off fit (by simp only [VectorBlock.area]; omega)))))
    have zero₁ := c.zeroReady start
    have zero₂ := (vectorKeep .copyX first.cursor 576 (by decide) (Or.inl (by decide))).trans
      ((first.keepsField c rootZero.regs 576 (by decide) (by decide)).trans zero₁)
    have sourceX := vectorKeep .zero start 256 (by decide) (Or.inr (by decide))
    have sourceT := (vectorKeep .copyX first.cursor 352 (by decide) (Or.inl (by decide))).trans
      ((first.keepsField c rootZero.regs 352 (by decide) (by decide)).trans
      (vectorKeep .zero start 352 (by decide) (Or.inr (by decide))))
    have vx := (vectorKeep .copyT last.cursor 256 (by decide) (Or.inr (by decide))).trans
      ((last.keepsField c middle.regs 256 (by decide) (by decide)).trans
      (c.copyReady .copyX first.cursor (.inl rfl)))
    have vt := c.copyReady .copyT last.cursor (.inr rfl)
    have negx := vx.trans first.value
    have negt := vt.trans last.value
    simp only [NegateSlot.offset, BitVec.ofNat_eq_ofNat] at negx negt
    rw [zero₁, sourceX] at negx
    rw [zero₂, sourceT] at negt
    have coord (state : Cpu) (off : Nat) (i : Fin 4) :
        coordinate (stackPoint state off) i =
          fieldAt state (state.regs.get .rsp + BitVec.ofNat 64 (off+32 * i.val)) := by
      unfold stackPoint
      rw [point_coordinate, BitVec.ofNat_add, BitVec.add_assoc]
    refine ⟨by simpa only [List.append_assoc] using final, ?_, ?_, ?_, ?_, ?_⟩
    · apply Vector.ext
      intro j jlt
      let i : Fin 4 := ⟨j / 32, by omega⟩
      let k : Fin 32 := ⟨j % 32, by omega⟩
      have split : i.val * 32+k.val = j := by dsimp [i,k]; omega
      have same : coordinate (stackPoint (vectorRun VectorBlock.copyT.code n) 128) i =
          coordinate (stackPoint before 128) i := by
        rw [coord, coord]
        exact noCopy _ (by have := i.isLt; omega) (by omega) (Or.inl (by have := i.isLt; omega))
          (Or.inl (by have := i.isLt; omega)) (Or.inl (by have := i.isLt; omega))
      have eq := congrArg (fun v : PointEncode.Encoding => v[k.val]) same
      simpa only [coordinate, Vector.getElem_ofFn, split] using eq
    · rw [coord, coord]; exact negx
    · rw [coord, coord]; exact noCopy 288 (by decide) (by decide) (Or.inl (by decide)) (Or.inr (by decide)) (Or.inl (by decide))
    · rw [coord, coord]; exact noCopy 320 (by decide) (by decide) (Or.inl (by decide)) (Or.inr (by decide)) (Or.inl (by decide))
    · rw [coord, coord]; exact negt
  refine ⟨_, _, _, consume a l rfl z.1 lx rfl copies.1 ln rfl close.1,
    consume b r rfl z.2 rx rfl copies.2 rn rfl close.2, ?_⟩
  simp only [List.length_append]
  have hz : ez.length = 3 := rfl
  have hx : ec.length = 4 := rfl
  have ht : et.length = 4 := rfl
  omega

end Crypto.Ed25519.Verify.X86_64
