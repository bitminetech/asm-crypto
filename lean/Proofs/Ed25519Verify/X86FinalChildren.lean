import Proofs.Ed25519Verify.X86PointData

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint regionSlice_valid)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed fields)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt input rightInput output inputRegion rightRegion outputRegion)

theorem EntryInput.dispatchPoint {profile base scope root s seen} (a : EntryInput profile base scope root)
    (stage : Stage) (cursor : Cursor base root scope seen s stage.start)
    (target : canonical (stage.address base) = true)
    (off : Nat) (fit : 1176 + off + 128 ≤ 1840) :
    pointAt (stage.entry s) (s.regs.get .rsp + BitVec.ofNat 64 off) =
      pointAt s (s.regs.get .rsp + BitVec.ofNat 64 off) := by
  have stable : KeepsSlice s (stage.entry s) (regionSlice (frame root) (1176+off) 128) := by
    intro p hit
    exact a.childFrame stage cursor rfl target p
      (fun link => regionSlices_disjoint _ 1168 8 _ _ a.frameValid (by omega) fit p ⟨link, hit⟩)
  have address : (regionSlice (frame root) (1176+off) 128).base = s.regs.get .rsp + BitVec.ofNat 64 off :=
    congrArg Region.base (cursor.regs.regionAt off 128)
  rw [← address]
  exact stable.point (regionSlice_valid _ _ _ a.frameValid fit) rfl

theorem EntryInput.addOperands {profile base scope root s seen} (a : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s Stage.add.start) :
    input (Stage.add.entry s) = pointAt s (s.regs.get .rsp + 128#64) ∧
      rightInput (Stage.add.entry s) = pointAt s (s.regs.get .rsp + 256#64) := by
  obtain ⟨_, call⟩ := a.dispatch .add cursor.replay cursor.regs.stack cursor.pc cursor.live a.addTarget
  unfold input rightInput inputRegion rightRegion
  rw [show (Stage.add.entry s).regs.get .rdi = _ from congrArg Prod.fst call.args,
    show (Stage.add.entry s).regs.get .rsi = _ from congrArg (fun p => p.2.1) call.args]
  exact ⟨a.dispatchPoint .add cursor a.addTarget 128 (by decide),
    a.dispatchPoint .add cursor a.addTarget 256 (by decide)⟩

theorem EntryInput.encodeOperand {profile base scope root s seen} (a : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s Stage.encode.start) :
    PointEncode.X86_64.pointAt (Stage.encode.entry s) = pointAt s (s.regs.get .rsp + 384#64) := by
  obtain ⟨_, call⟩ := a.dispatch .encode cursor.replay cursor.regs.stack cursor.pc cursor.live a.encodeTarget
  change pointAt (Stage.encode.entry s) ((Stage.encode.entry s).regs.get .rdi) = _
  rw [show (Stage.encode.entry s).regs.get .rdi = _ from congrArg Prod.fst call.args]
  exact a.dispatchPoint .encode cursor a.encodeTarget 384 (by decide)

def accumulator (s : Cpu) : PointBytes := pointAt s (s.regs.get .rsp + 384#64)

structure AdditionCursor {base root scope seen s} (next : List Event) (out : Cpu) : Prop where
  cursor : Cursor base root scope (seen ++ next) out Stage.encode.start
  formed : WellFormed (accumulator out)
  sum : (fields (accumulator out)).point =
    PublicKey.add (fields (pointAt s (s.regs.get .rsp + 128#64))).point
      (fields (pointAt s (s.regs.get .rsp + 256#64))).point

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
attribute [local irreducible] pointAt fields in
theorem EntryInput.addCursor {profile base scope root other s t seen}
    (a : EntryInput profile base scope root) (b : EntryInput profile base scope other)
    (l : Cursor base root scope seen s Stage.add.start) (r : Cursor base other scope seen t Stage.add.start)
    (lf : WellFormed (input (Stage.add.entry s))) (lg : WellFormed (rightInput (Stage.add.entry s)))
    (rf : WellFormed (input (Stage.add.entry t))) (rg : WellFormed (rightInput (Stage.add.entry t)))
    (sp : root.regs.get .rsp = other.regs.get .rsp) :
    ∃ s' t' next, @AdditionCursor base root scope seen s next s' ∧
      @AdditionCursor base other scope seen t next t' ∧ next.length ≤ 1776 := by
  have same := l.regs.stack.trans (sp ▸ r.regs.stack.symm)
  obtain ⟨s', t', events, left, right, count, al, br⟩ :=
    add_pair (a.doAdd l lf lg) (b.doAdd r rf rg) same
  have consume {root before out} (c : EntryInput profile base scope root)
      (cursor : Cursor base root scope seen before Stage.add.start)
      (f : WellFormed (input (Stage.add.entry before))) (g : WellFormed (rightInput (Stage.add.entry before)))
      (ran : Sign.X86_64.Replay scope (Stage.add.entry before) events out)
      (done : AddCompleted (c.doAdd cursor f g) out) :
      @AdditionCursor base root scope seen before (Stage.add.trace base (before.regs.get .rsp) ++ events) out := by
    have ret := c.returnedChild cursor c.addTarget ran done.pc done.result.running done.stack done.saved
      456 712 1560 128 (by decide) (by decide) done.frame
    have dest : output (Stage.add.entry before) out = accumulator out := by
      change pointAt out ((Stage.add.entry before).regs.get .rdx) = pointAt out (out.regs.get .rsp + 384#64)
      rw [show (Stage.add.entry before).regs.get .rdx = _ from
        congrArg (fun x => x.2.2.1) (c.doAdd cursor f g).call.args, done.stack]
      rfl
    have ops := c.addOperands cursor
    have coords := done.result.coordinates
    change (fields (output (Stage.add.entry before) out)).point =
      PublicKey.add (fields (input (Stage.add.entry before))).point (fields (rightInput (Stage.add.entry before))).point at coords
    rw [dest, ops.1, ops.2] at coords
    have formed := done.result.valid
    change WellFormed (output (Stage.add.entry before) out) at formed
    rw [dest] at formed
    exact ⟨ret.1, formed, coords⟩
  have one := consume a l lf lg left al
  have two := consume b r rf rg right br
  rw [← same] at two
  refine ⟨_, _, _, one, two, ?_⟩
  rw [List.length_append, show (Stage.add.trace base (s.regs.get .rsp)).length = 4 from rfl]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
attribute [local irreducible] pointAt PointEncode.reference in
theorem EntryInput.encodeCursor {profile base scope root other s t seen}
    (a : EntryInput profile base scope root) (b : EntryInput profile base scope other)
    (l : Cursor base root scope seen s Stage.encode.start) (r : Cursor base other scope seen t Stage.encode.start)
    (lf : WellFormed (accumulator s)) (rf : WellFormed (accumulator t))
    (sp : root.regs.get .rsp = other.regs.get .rsp) :
    ∃ s' t' next, Cursor base root scope (seen ++ next) s' 440 ∧
      Cursor base other scope (seen ++ next) t' 440 ∧ next.length ≤ PointEncode.X86_64.instructionBound + 3 ∧
      fieldAt s' (s'.regs.get .rsp) = (PointEncode.reference (accumulator s)).2 ∧
      fieldAt t' (t'.regs.get .rsp) = (PointEncode.reference (accumulator t)).2 := by
  have same := l.regs.stack.trans (sp ▸ r.regs.stack.symm)
  let la := a.doEncode l ((a.encodeOperand l).symm ▸ lf)
  let rb := b.doEncode r ((b.encodeOperand r).symm ▸ rf)
  obtain ⟨s', t', events, left, right, count, al, br⟩ := encode_pair la rb same
  have consume {root before out} (c : EntryInput profile base scope root)
      (cursor : Cursor base root scope seen before Stage.encode.start)
      (f : WellFormed (PointEncode.X86_64.pointAt (Stage.encode.entry before)))
      (ran : Sign.X86_64.Replay scope (Stage.encode.entry before) events out)
      (done : EncodeCompleted (c.doEncode cursor f) out) :
      Cursor base root scope (seen ++ (Stage.encode.trace base (before.regs.get .rsp) ++ events)) out 440 ∧
        fieldAt out (out.regs.get .rsp) = (PointEncode.reference (accumulator before)).2 := by
    have ret := c.returnedChild cursor c.encodeTarget ran done.pc done.result.live done.stack done.saved
      776 392 1176 32 (by decide) (by decide) done.frame
    have raw := done.result.bytes
    have result : Crypto.Ed25519.FePow.X86_64.fieldAt out ((Stage.encode.entry before).regs.get .rsi) =
      (PointEncode.reference (PointEncode.X86_64.pointAt (Stage.encode.entry before))).2 := raw
    have addr : (Stage.encode.entry before).regs.get .rsi = before.regs.get .rsp :=
      congrArg (fun p => p.2.1) (c.doEncode cursor f).call.args
    rw [addr, ← done.stack, c.encodeOperand cursor] at result
    exact ⟨ret.1, result⟩
  have one := consume a l ((a.encodeOperand l).symm ▸ lf) left al
  have two := consume b r ((b.encodeOperand r).symm ▸ rf) right br
  rw [← same] at two
  refine ⟨_, _, _, one.1, two.1, ?_, one.2, two.2⟩
  rw [List.length_append, show (Stage.encode.trace base (s.regs.get .rsp)).length = 3 from rfl]
  omega

end Crypto.Ed25519.Verify.X86_64
