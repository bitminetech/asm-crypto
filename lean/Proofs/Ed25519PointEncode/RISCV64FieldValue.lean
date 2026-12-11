import Proofs.Ed25519PointEncode.RISCV64ChildFrame
import Proofs.Ed25519PointEncode.ARM64ByteWords

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt scope inputRegion outputRegion exponentRegion)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside readWords_byte)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def localAddr (s : CPU) (i : Nat) : Addr := (slice (stackRegion s) i 32).base

theorem coordinateAt (s : CPU) (i : Fin 4) :
    coordinate (pointAt s) i = fieldAt s ((inputRegion s).base + BitVec.ofNat 64 (i.val * 32)) := by
  apply Vector.ext
  intro j hj
  simp only [pointAt, coordinate, Vector.getElem_ofFn, BitVec.ofNat_add, fieldAt]
  rw [← BitVec.add_assoc]
  exact (readWords_byte _ _ ⟨j, hj⟩).symm

theorem heldField {s t : CPU} {region : Region} (valid : region.Valid) (extent : region.bytes = 32)
    (cells : ∀ p, region.Contains p → s.mem.cells p = t.mem.cells p) :
    fieldAt s region.base = fieldAt t region.base := by
  have word (off : Nat) (fits : off + 8 ≤ 32) :
      s.mem.read64 (region.base + BitVec.ofNat 64 off) = t.mem.read64 (region.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (caller_region_contains_offset region valid _ (by rw [extent]; have := i.isLt; omega))
  have w0 := word 0 (by decide)
  simp only [BitVec.add_zero] at w0
  have w8 : s.mem.read64 (region.base + 8) = t.mem.read64 (region.base + 8) := word 8 (by decide)
  have w16 : s.mem.read64 (region.base + 16) = t.mem.read64 (region.base + 16) := word 16 (by decide)
  have w24 : s.mem.read64 (region.base + 24) = t.mem.read64 (region.base + 24) := word 24 (by decide)
  unfold fieldAt Crypto.X25519.Add.RISCV64.memoryWords
  rw [w0, w8, w16, w24]

theorem localField {base : Addr} (c : Invocation base) {s t : CPU} {off : Nat} (fits : off + 32 ≤ 480)
    (kept : ∀ p, (slice (stackRegion c.cpu) off 32).Contains p → s.mem.cells p = t.mem.cells p) :
    fieldAt s (localAddr c.cpu off) = fieldAt t (localAddr c.cpu off) :=
  heldField (slice_valid c.stack.ram.noWrap fits (by decide)) rfl kept

theorem inputField {base : Addr} (c : Invocation base) {s t : CPU} {off : Nat} (fits : off + 32 ≤ 128)
    (kept : ∀ p, (inputRegion c.cpu).Contains p → s.mem.cells p = t.mem.cells p) :
    fieldAt s (slice (inputRegion c.cpu) off 32).base = fieldAt t (slice (inputRegion c.cpu) off 32).base :=
  heldField (slice_valid c.inputRAM.noWrap fits (by decide)) rfl
    (fun p inSlice => kept p (slice_inside c.inputRAM.noWrap fits (by decide) p inSlice))

theorem powerKeeps {base : Addr} (c : Invocation base) (s : CPU)
    (kept : ∀ p, ¬(scope (powerBase base) (powerEntry c.cpu)).exclusive p →
      s.mem.cells p = (powerEntry c.cpu).mem.cells p)
    (p : Addr) (scratch : ¬(slice (stackRegion c.cpu) 0 272).Contains p)
    (result : ¬(slice (stackRegion c.cpu) 272 32).Contains p) :
    s.mem.cells p = (powerEntry c.cpu).mem.cells p := by
  apply kept
  change ¬((Crypto.Ed25519.FePow.RISCV64.stackRegion (powerEntry c.cpu)).Contains p ∨
    (Crypto.Ed25519.FePow.RISCV64.outputRegion (powerEntry c.cpu)).Contains p)
  rw [powerStackIdentity, powerOutputSlice]
  exact fun h => h.elim scratch result

theorem powerValueInLocals {base : Addr} (c : Invocation base) (s : CPU)
    (result : fieldAt s ((powerEntry c.cpu).reg 12#5) = Crypto.Ed25519.FePow.foldedReference
      (fieldAt (powerEntry c.cpu) ((powerEntry c.cpu).reg 10#5))
      (fieldAt (powerEntry c.cpu) ((powerEntry c.cpu).reg 11#5))) :
    fieldAt s (localAddr c.cpu 272) =
      Crypto.Ed25519.FePow.foldedReference (coordinate (pointAt c.cpu) 2) inverseExponent := by
  let input := slice (inputRegion c.cpu) 64 32
  change fieldAt s (Crypto.Ed25519.FePow.RISCV64.outputRegion (powerEntry c.cpu)).base =
    Crypto.Ed25519.FePow.foldedReference
      (fieldAt (powerEntry c.cpu) (Crypto.Ed25519.FePow.RISCV64.inputRegion (powerEntry c.cpu)).base)
      (fieldAt (powerEntry c.cpu) (Crypto.Ed25519.FePow.RISCV64.exponentRegion (powerEntry c.cpu)).base) at result
  rw [powerOutputSlice, powerInputSlice, powerExponentIdentity c] at result
  have exponent : fieldAt (powerEntry c.cpu) (exponentRegion base).base = inverseExponent := by
    unfold fieldAt
    rw [powerExponentWords c, c.literal]
  have kept : fieldAt (powerEntry c.cpu) input.base = fieldAt c.cpu input.base := by
    apply inputField c (off := 64) (by decide)
    intro p h
    have shared : readFootprint base c.cpu p := .inr (.inr (.inr (.inr (.inr h))))
    exact powerOutside c p (fun stack => c.stackShared p stack shared) shared
  rw [coordinateAt c.cpu 2]
  rw [show (inputRegion c.cpu).base + BitVec.ofNat 64 ((2 : Fin 4).val * 32) = input.base from rfl]
  rw [← kept, ← exponent]
  exact result

theorem multiplyValue {base : Addr} {c : Invocation base} {s out : CPU} (x : Bool)
    (a : base.toNat % 8 = 0) (tail : FieldTail c (multiplyStage x) s)
    (result : Crypto.Ed25519.FeMul.RISCV64.Standard.Result (multiplyCaller a x tail) out) :
    fieldAt out (localAddr c.cpu (looseOffset x)) =
      Crypto.Ed25519.FeMul.reference
        (fieldAt s (slice (inputRegion c.cpu) (pointOffset x) 32).base)
        (fieldAt s (localAddr c.cpu 272)) := by
  let called := execute (multiplyStage x).code s
  have actual := result.exactBytes
  change fieldAt out (Crypto.Ed25519.FeMul.RISCV64.resultAddr called) = Crypto.Ed25519.FeMul.reference
    (fieldAt called (Crypto.Ed25519.FeMul.RISCV64.leftAddr called))
    (fieldAt called (Crypto.Ed25519.FeMul.RISCV64.rightAddr called)) at actual
  rw [show Crypto.Ed25519.FeMul.RISCV64.resultAddr called = _ from congrArg Region.base (multiplyOutput x tail),
    show Crypto.Ed25519.FeMul.RISCV64.leftAddr called = _ from congrArg Region.base (multiplyLeft x tail),
    show Crypto.Ed25519.FeMul.RISCV64.rightAddr called = _ from congrArg Region.base (multiplyRight x tail)] at actual
  have kept (p : Addr) : fieldAt called p = fieldAt s p := by
    unfold fieldAt Crypto.X25519.Add.RISCV64.memoryWords called
    rw [(multiplyStage x).argumentEffect s |>.memory]
  rw [kept, kept] at actual
  exact actual

theorem freezeValue {base : Addr} {c : Invocation base} {s out : CPU} (x : Bool)
    (a : base.toNat % 8 = 0) (tail : FieldTail c (freezeStage x) s)
    (result : Crypto.Ed25519.Freeze.RISCV64.Standard.Result (freezeCaller a x tail) out) :
    fieldAt out (localAddr c.cpu (canonicalOffset x)) =
      Crypto.Ed25519.Freeze.rfcFreeze (fieldAt s (localAddr c.cpu (looseOffset x))) := by
  let called := execute (freezeStage x).code s
  let input := Crypto.Ed25519.Freeze.RISCV64.Standard.inputAddr called
  let dst := Crypto.Ed25519.Freeze.RISCV64.Standard.resultAddr called
  have val := result.fieldValue
  change Crypto.Ed25519.Freeze.Canonical (fieldAt called input) (fieldAt out dst) at val
  have value : EthLib.Base.ByteOrder.ofLE (fieldAt out dst) =
      Crypto.Ed25519.Freeze.reference (fieldAt called input) := val
  have place : dst = localAddr c.cpu (canonicalOffset x) := congrArg Region.base (freezeDestination x tail)
  have source : input = localAddr c.cpu (looseOffset x) := congrArg Region.base (freezeSource x tail)
  have kept (p : Addr) : fieldAt called p = fieldAt s p := by
    unfold fieldAt Crypto.X25519.Add.RISCV64.memoryWords called
    rw [(freezeStage x).argumentEffect s |>.memory]
  rw [place, source, kept] at value
  have exactLE := congrArg (EthLib.Base.ByteOrder.toLE 32)
    (value.trans (Crypto.Ed25519.Freeze.rfcFreeze_value _).symm)
  simpa only [EthLib.Base.ByteOrder.toLE_ofLE] using exactLE

end Crypto.Ed25519.PointEncode.RISCV64
