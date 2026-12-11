import Proofs.Ed25519PointEncode.ARM64FieldChild
import Proofs.Ed25519PointEncode.ARM64Platform

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (fieldRegion)

def freezeStage (x : Bool) : FieldStage := if x then .freezeX else .freezeY

def freezeSourceOffset (x : Bool) : Nat := if x then 288 else 320

def freezeDestinationOffset (x : Bool) : Nat := if x then 256 else 288

structure EncoderTail {base : Word} (c : Invocation base) (s : State) (offset : Nat) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 offset
  live : s.status = .Running
  stack : s.sp = c.cpu.sp - 192#64
  stackAligned : s.spAligned = true
  localsAligned : s.sp.toNat % 8 = 0
  platform : Crypto.Poly1305.ARM64.NativeABIFields c.cpu s
  point : s.readReg64 .x20 = (inputRegion c.cpu).base
  destination : s.readReg64 .x19 = (outputRegion c.cpu).base
  encoder : (image base).CodeLoaded s.mem
  multiplier : (Crypto.Ed25519.FeMul.ARM64.image (multiplyRegion base).base).CodeLoaded s.mem
  freeze : (Crypto.Ed25519.Freeze.ARM64.image (freezeRegion base).base).CodeLoaded s.mem
  stackRead : ∀ p, (stackRegion c.cpu).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion c.cpu).Contains p → s.mem.canWrite p 1 = true
  pointRead : ∀ p, (inputRegion c.cpu).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputRegion c.cpu).Contains p → s.mem.canWrite p 1 = true

abbrev FieldTail {base : Word} (c : Invocation base) (s : State) (stage : FieldStage) :=
  EncoderTail c s stage.start

theorem freezeCallSource {base : Word} {c : Invocation base} {s : State}
    (x : Bool) (tail : FieldTail c s (freezeStage x)) :
    fieldRegion (Crypto.Ed25519.Freeze.ARM64.Standard.inputAddr ((freezeStage x).enter s)) =
      slice (stackRegion c.cpu) (freezeSourceOffset x) 32 := by
  rw [show Crypto.Ed25519.Freeze.ARM64.Standard.inputAddr ((freezeStage x).enter s) = _ from
    ((freezeStage x).arguments s).1]
  cases x <;> simp only [slice, stackRegion, fieldRegion, freezeSourceOffset, freezeStage,
    FieldStage.operand1, Bool.false_eq_true, if_false, if_true, tail.stack] <;> congr 1 <;> bv_omega

theorem freezeCallDestination {base : Word} {c : Invocation base} {s : State}
    (x : Bool) (tail : FieldTail c s (freezeStage x)) :
    fieldRegion (Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr ((freezeStage x).enter s)) =
      slice (stackRegion c.cpu) (freezeDestinationOffset x) 32 := by
  rw [show Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr ((freezeStage x).enter s) = _ from
    ((freezeStage x).arguments s).2.1]
  cases x <;> simp only [slice, stackRegion, fieldRegion, freezeDestinationOffset, freezeStage,
    FieldStage.operand2, Bool.false_eq_true, if_false, if_true, tail.stack] <;> congr 1 <;> bv_omega

theorem freezeSourceFits (x : Bool) : freezeSourceOffset x + 32 ≤ 448 := by cases x <;> decide

theorem freezeDestinationFits (x : Bool) : freezeDestinationOffset x + 32 ≤ 448 := by cases x <;> decide

private theorem freezeSeparated (x : Bool) : freezeDestinationOffset x + 32 ≤ freezeSourceOffset x := by
  cases x <;> decide

private theorem freezeStackAligned {base : Word} {c : Invocation base} {s : State}
    (x : Bool) (tail : FieldTail c s (freezeStage x)) :
    ((freezeStage x).enter s).spAligned = true := by
  change (((freezeStage x).enter s).sp &&& 15 == 0) = true
  rw [((freezeStage x).arguments s).2.2.2.2.1]
  exact tail.stackAligned

set_option maxHeartbeats 2500000 in
def childFreeze {base : Word} {c : Invocation base} {s : State}
    (x : Bool) (tail : FieldTail c s (freezeStage x)) :
    Crypto.Ed25519.Freeze.ARM64.Standard.Invocation (freezeRegion base).base := by
  let child := (freezeStage x).enter s
  have ars := (freezeStage x).arguments s
  have si := freezeCallSource x tail
  have so := freezeCallDestination x tail
  have locInput : ∀ p, (fieldRegion (Crypto.Ed25519.Freeze.ARM64.Standard.inputAddr child)).Contains p →
      (stackRegion c.cpu).Contains p := by rw [si]; exact slice_inside c.stackValid (freezeSourceFits x) (by decide)
  have locOutput : ∀ p, (fieldRegion (Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr child)).Contains p →
      (stackRegion c.cpu).Contains p := by rw [so]; exact slice_inside c.stackValid (freezeDestinationFits x) (by decide)
  refine {
    cpu := child
    pc := ?_
    live := ars.2.2.2.2.2.1.trans tail.live
    code := by rw [show child.mem = s.mem from ars.2.2.2.2.2.2.1]; exact tail.freeze
    codeExtent := c.freezeFits
    resultExtent := by rw [so]; exact slice_valid c.stackValid (freezeDestinationFits x) (by decide)
    inputExtent := by rw [si]; exact slice_valid c.stackValid (freezeSourceFits x) (by decide)
    inputDisjoint := ?_
    codeDisjoint := fun p h => c.stackShared p (locOutput p h.1) (.inr (.inr (.inr (.inl h.2))))
    alignedResult := ?_
    alignedInput := ?_
    alignedStack := freezeStackAligned x tail
    alignedReturn := ?_
    readInput := fun p h => ars.2.2.2.2.2.2.1 ▸ tail.stackRead p (locInput p h)
    writeResult := fun p h => ars.2.2.2.2.2.2.1 ▸ tail.stackWrite p (locOutput p h)
  }
  · rw [show child.pc = _ from ars.2.2.2.2.2.2.2.1, tail.pc]
    cases x
    · change base + 100#64 + 1052#64 = base + 1152#64
      rw [BitVec.add_assoc]
      rfl
    · change base + 88#64 + 1064#64 = base + 1152#64
      rw [BitVec.add_assoc]
      rfl
  · rw [si, so]
    intro p h
    obtain ⟨out, inp⟩ := h
    unfold Region.Contains at out inp
    rw [slice_base c.stackValid (freezeDestinationFits x) (by decide)] at out
    rw [slice_base c.stackValid (freezeSourceFits x) (by decide)] at inp
    change _ ∧ p.toNat < (stackRegion c.cpu).base.toNat + freezeDestinationOffset x + 32 at out
    change (stackRegion c.cpu).base.toNat + freezeSourceOffset x ≤ p.toNat ∧ _ at inp
    have := freezeSeparated x
    omega
  · rw [show Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr child = _ from ars.2.1]
    cases x
    · exact alignedOffset s.sp 32 tail.localsAligned (by decide)
    · exact tail.localsAligned
  · rw [show Crypto.Ed25519.Freeze.ARM64.Standard.inputAddr child = _ from ars.1]
    cases x
    · exact alignedOffset s.sp 64 tail.localsAligned (by decide)
    · exact alignedOffset s.sp 32 tail.localsAligned (by decide)
  · rw [show child.readReg64 .lr = _ from ars.2.2.2.2.2.2.2.2, tail.pc]
    have divisible (off : Word) (h : off.toNat % 4 = 0) : (base + off).toNat % 4 = 0 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
      have := c.codeAligned
      omega
    cases x
    · change (base + 100#64 + 12#64).toNat % 4 = 0
      rw [BitVec.add_assoc]
      exact divisible 112#64 (by decide)
    · change (base + 88#64 + 12#64).toNat % 4 = 0
      rw [BitVec.add_assoc]
      exact divisible 100#64 (by decide)

end Crypto.Ed25519.PointEncode.ARM64
