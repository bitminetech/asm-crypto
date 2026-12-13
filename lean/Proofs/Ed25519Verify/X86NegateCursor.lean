import Proofs.Ed25519Verify.X86NegateValue

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_write64)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.Ed25519.Sub.X86_64 (storeWords leftAddr rightAddr resultAddr)
open Native (vectorRun vectorTrace)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)

def zeroEncoding : PointEncode.Encoding := toLE 32 0

theorem zeroEncoding_value : ofLE zeroEncoding = 0 := by
  rw [zeroEncoding, EthLib.Base.ByteOrder.ofLE_toLE, Nat.zero_mod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem zero_field (s : Cpu) :
    fieldAt (vectorRun VectorBlock.zero.code s) (s.regs.get .rsp + 576#64) = zeroEncoding := by
  let words : Crypto.X25519.Add.Words := ⟨0, 0, 0, 0⟩
  have mem : byteView (vectorRun VectorBlock.zero.code s).mem =
      storeWords (byteView s.mem) (s.regs.get .rsp + 576#64) words := by
    rw [zeroed_mem]
    unfold storeVector
    simp only [byteView_write64]
    let sp := s.regs.get .rsp
    change (((((byteView s.mem).write64 (sp + 576#64) 0).write64
      (sp + 576#64 + 8#64) 0).write64 (sp + 592#64) 0).write64
      (sp + 592#64 + 8#64) 0) = storeWords (byteView s.mem) (sp + 576#64) words
    have top : sp + 592#64 = sp + 576#64 + (16 : Val) := by bv_omega
    have last : sp + 592#64 + 8#64 = sp + 576#64 + (24 : Val) := by bv_omega
    rw [last, top]
    rfl
  have result := written_field mem
  have zero : ofLE words.bytes = 0 := by
    rw [Crypto.X25519.Add.ofLE_words]
    simp [words, Crypto.X25519.Add.Words.value]
  exact result.trans ((toLE_ofLE words.bytes).symm.trans (congrArg (toLE 32) zero))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
attribute [local irreducible] fieldAt in
theorem copied_field (s : Cpu) (b : VectorBlock) (which : b = .copyX ∨ b = .copyT) :
    let off : Val := if b = .copyX then 256 else 352
    fieldAt (vectorRun b.code s) (s.regs.get .rsp + off) = fieldAt s (s.regs.get .rsp) := by
  dsimp only
  apply Vector.ext
  intro j h
  apply UInt8.eq_of_toBitVec_eq
  let i : Fin 32 := ⟨j, h⟩
  change (fieldAt _ _)[i.val].toBitVec = (fieldAt _ _)[i.val].toBitVec
  rw [field_byte _ _ i, field_byte _ _ i]
  rw [copied_mem s b which]
  exact copyBytes i

def NegateSlot.offset (slot : NegateSlot) : Nat :=
  match slot with
  | .x => 256
  | .t => 352

theorem EntryInput.dispatchField {profile base scope root s seen} (a : EntryInput profile base scope root)
    (stage : Stage) (cursor : Cursor base root scope seen s stage.start)
    (target : canonical (stage.address base) = true)
    (off : Nat) (fit : 1176 + off + 32 ≤ 1840) :
    fieldAt (stage.entry s) (s.regs.get .rsp + BitVec.ofNat 64 off) =
      fieldAt s (s.regs.get .rsp + BitVec.ofNat 64 off) := by
  have stable : KeepsSlice s (stage.entry s) (regionSlice (frame root) (1176+off) 32) := by
    intro p hit
    exact a.childFrame stage cursor rfl target p
      (fun link => regionSlices_disjoint _ 1168 8 _ _ a.frameValid (by omega) fit p ⟨link, hit⟩)
  have address : (regionSlice (frame root) (1176+off) 32).base =
      s.regs.get .rsp + BitVec.ofNat 64 off := congrArg Region.base (cursor.regs.regionAt off 32)
  rw [← address]
  exact stable.field (regionSlice_valid _ _ _ a.frameValid fit) rfl

structure NegationCursor {base root scope seen s} (slot : NegateSlot) (next : List Event) (out : Cpu) : Prop where
  cursor : Cursor base root scope (seen ++ next) out (slot.stage.site + 5)
  value : fieldAt out (out.regs.get .rsp) =
    Sub.reference (fieldAt s (s.regs.get .rsp + 576#64))
      (fieldAt s (s.regs.get .rsp + BitVec.ofNat 64 slot.offset))
  outside : ∀ p, ¬(regionSlice (frame root) 1168 8).Contains p →
    ¬(regionSlice (frame root) 1176 32).Contains p → out.mem.read p = s.mem.read p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
attribute [local irreducible] fieldAt Sub.reference in
theorem EntryInput.negateCursor {profile base scope root other s t seen} (slot : NegateSlot)
    (a : EntryInput profile base scope root) (b : EntryInput profile base scope other)
    (l : Cursor base root scope seen s slot.stage.start) (r : Cursor base other scope seen t slot.stage.start)
    (sp : root.regs.get .rsp = other.regs.get .rsp) :
    ∃ s' t' next, @NegationCursor base root scope seen s slot next s' ∧
      @NegationCursor base other scope seen t slot next t' ∧ next.length ≤ 27 := by
  have same := l.regs.stack.trans (sp ▸ r.regs.stack.symm)
  obtain ⟨events, left, right, count, al, br⟩ := negate_pair (a.doNegate slot l) (b.doNegate slot r) same
  have consume {root before out} (c : EntryInput profile base scope root)
      (cursor : Cursor base root scope seen before slot.stage.start)
      (ran : Sign.X86_64.Replay scope (slot.stage.entry before) events out)
      (done : NegateCompleted (c.doNegate slot cursor) out) :
      @NegationCursor base root scope seen before slot (slot.stage.trace base (before.regs.get .rsp) ++ events) out := by
    have ret := c.returnedChild cursor (c.negateTarget slot) ran done.pc done.live done.stack done.saved
      0 0 1176 32 (by decide) (by decide) (fun p _ => done.frame p)
    have empty (p : Val) : ¬(regionSlice (frame root) 0 0).Contains p := by
      intro h
      have lo := h.1
      have hi := h.2
      change p.toNat < (regionSlice (frame root) 0 0).base.toNat + 0 at hi
      change (regionSlice (frame root) 0 0).base.toNat ≤ p.toNat at lo
      omega
    refine ⟨ret.1, ?_, fun p link dest => ret.2 p link (empty p) dest⟩
    have value := negate_frame_value done.memory
    have call := (c.doNegate slot cursor).call
    have arg1 : leftAddr (slot.stage.entry before) = before.regs.get .rsp + 576#64 := by
      cases slot <;> exact congrArg Prod.fst call.args
    have arg2 : rightAddr (slot.stage.entry before) = before.regs.get .rsp + BitVec.ofNat 64 slot.offset := by
      cases slot <;> exact congrArg (fun p => p.2.1) call.args
    have arg3 : resultAddr (slot.stage.entry before) = out.regs.get .rsp := by
      rw [done.stack]
      cases slot <;> exact congrArg (fun p => p.2.2.1) call.args
    rw [arg1, arg2, arg3, c.dispatchField slot.stage cursor (c.negateTarget slot) 576 (by decide),
      c.dispatchField slot.stage cursor (c.negateTarget slot) slot.offset (by cases slot <;> decide)] at value
    exact value
  have one := consume a l left al
  have two := consume b r right br
  rw [← same] at two
  refine ⟨_, _, _, one, two, ?_⟩
  have countSetup : (slot.stage.trace base (s.regs.get .rsp)).length = 4 := by cases slot <;> rfl
  rw [List.length_append, countSetup]
  omega

theorem EntryInput.vectorPair {profile base scope root other s t seen} (block : VectorBlock)
    (a : EntryInput profile base scope root) (b : EntryInput profile base scope other)
    (l : Cursor base root scope seen s block.offset) (r : Cursor base other scope seen t block.offset)
    (sp : root.regs.get .rsp = other.regs.get .rsp)
    (sig : root.regs.get .rdx = other.regs.get .rdx) (key : root.regs.get .rdi = other.regs.get .rdi) :
    let events := vectorTrace block.code s.rip s.regs
    Cursor base root scope (seen ++ events) (vectorRun block.code s) block.finish ∧
    Cursor base other scope (seen ++ events) (vectorRun block.code t) block.finish := by
  have left := (a.runVector block l).1
  have right := (b.runVector block r).1
  have same : vectorTrace block.code s.rip s.regs = vectorTrace block.code t.rip t.regs := by
    rw [l.pc, r.pc]
    exact block.pairTrace _ _ _ (l.regs.signature.trans (sig ▸ r.regs.signature.symm))
      (l.regs.key.trans (key ▸ r.regs.key.symm)) (l.regs.stack.trans (sp ▸ r.regs.stack.symm))
  exact ⟨left, same.symm ▸ right⟩

end Crypto.Ed25519.Verify.X86_64
