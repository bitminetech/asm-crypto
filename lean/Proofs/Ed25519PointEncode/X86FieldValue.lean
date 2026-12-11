import Proofs.Ed25519PointEncode.X86ChildFrame
import Proofs.Ed25519PointEncode.ARM64ByteWords

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Ed25519.FePow.X86_64 (fieldAt field_eq_of_bytes outputArea inputArea exponentArea)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices readWords_byte)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def localAddr (s : Cpu) (i : Nat) : Val := (slice (stackRegion s) i 32).base

theorem memoryWords_bytes (s : Cpu) (p : Val) (i : Fin 32) :
    (memoryWords s p).bytes[i.val] = UInt8.ofBitVec (s.mem.read (p + BitVec.ofNat 64 i.val)) := by
  have value : memoryWords s p = Crypto.X25519.Add.ARM64.readWords (byteView s.mem) p := by
    simp only [memoryWords, Crypto.X25519.Add.ARM64.readWords, byteView_read64]
  rw [value, readWords_byte]
  rfl

theorem coordinateAt (s : Cpu) (i : Fin 4) :
    coordinate (pointAt s) i = fieldAt s ((inputRegion s).base + BitVec.ofNat 64 (i.val * 32)) := by
  apply Vector.ext
  intro j hj
  simp only [pointAt, coordinate, Vector.getElem_ofFn, BitVec.ofNat_add, fieldAt]
  rw [← BitVec.add_assoc]
  exact (memoryWords_bytes _ _ ⟨j, hj⟩).symm

theorem heldField {s t : Cpu} {region : Region} (valid : region.Valid) (extent : region.bytes = 32)
    (cells : ∀ p, region.Contains p → s.mem.read p = t.mem.read p) :
    fieldAt s region.base = fieldAt t region.base := by
  apply field_eq_of_bytes
  intro i
  exact cells _ (caller_region_contains_offset region valid i.val (extent.symm ▸ i.isLt))

theorem powerValueInLocals {base : Val} (c : Invocation base) (aligned : PowerAlignment c) (s : Cpu)
    (result : (powerCaller c aligned).Result s) :
    fieldAt s (localAddr c.cpu 240) =
      Crypto.Ed25519.FePow.foldedReference (coordinate (pointAt c.cpu) 2) inverseExponent := by
  let input := slice (inputRegion c.cpu) 64 32
  have actual := result.value
  change fieldAt s (outputArea (powerEntry c.cpu)).base =
    Crypto.Ed25519.FePow.foldedReference
      (fieldAt (powerEntry c.cpu) (inputArea (powerEntry c.cpu)).base)
      (fieldAt (powerEntry c.cpu) (exponentArea (powerEntry c.cpu)).base) at actual
  rw [powerOutputSlice c, powerInputSlice c, powerExponentIdentity c] at actual
  have exponent : fieldAt (powerEntry c.cpu) (exponentRegion base).base = inverseExponent := by
    unfold fieldAt
    rw [powerExponentWords c, c.literal]
  have kept : fieldAt (powerEntry c.cpu) input.base = fieldAt c.cpu input.base := by
    apply heldField (slice_valid c.inputFits (by simp [inputRegion]) (by decide)) rfl
    intro p h
    have inside := slice_inside c.inputFits (by simp [inputRegion]) (by decide) p h
    exact powerEntryOutside c p (fun stack => c.stackShared p stack (.inr (.inr (.inr (.inr (.inr (.inr inside)))))))
  rw [coordinateAt c.cpu 2]
  rw [show (inputRegion c.cpu).base + BitVec.ofNat 64 ((2 : Fin 4).val * 32) = input.base from rfl]
  rw [← kept, ← exponent]
  exact actual

open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.FeMul.X86_64 (leftAddr rightAddr resultAddr)

theorem localField {base : Val} (c : Invocation base) {s t : Cpu} {off : Nat} (fits : off + 32 ≤ 392)
    (kept : ∀ p, (slice (stackRegion c.cpu) off 32).Contains p → s.mem.read p = t.mem.read p) :
    fieldAt s (localAddr c.cpu off) = fieldAt t (localAddr c.cpu off) :=
  heldField (stackSliceValid c fits (by decide)) rfl kept

theorem inputField {base : Val} (c : Invocation base) {s t : Cpu} {off : Nat} (fits : off + 32 ≤ 128)
    (kept : ∀ p, (inputRegion c.cpu).Contains p → s.mem.read p = t.mem.read p) :
    fieldAt s (slice (inputRegion c.cpu) off 32).base = fieldAt t (slice (inputRegion c.cpu) off 32).base :=
  heldField (slice_valid c.inputFits fits (by decide)) rfl
    (fun p inSlice => kept p (slice_inside c.inputFits fits (by decide) p inSlice))

theorem multiplyValue {base : Val} {c : Invocation base} {s out : Cpu} (x : Bool)
    (a : PowerAlignment c) (tail : FieldTail c (multiplyStage x) s)
    (result : Crypto.Ed25519.FeMul.X86_64.Standard.Result (multiplyCaller a x tail) out) :
    fieldAt out (localAddr c.cpu (looseOffset x)) =
      Crypto.Ed25519.FeMul.reference
        (fieldAt s (slice (inputRegion c.cpu) (pointOffset x) 32).base)
        (fieldAt s (localAddr c.cpu 240)) := by
  have actual := result.exactBytes
  change fieldAt out (resultAddr ((multiplyStage x).called s)) = Crypto.Ed25519.FeMul.reference
    (fieldAt ((multiplyStage x).called s) (leftAddr ((multiplyStage x).called s)))
    (fieldAt ((multiplyStage x).called s) (rightAddr ((multiplyStage x).called s))) at actual
  rw [show resultAddr ((multiplyStage x).called s) = _ from congrArg Region.base (multiplyOutput x tail),
    show leftAddr ((multiplyStage x).called s) = _ from congrArg Region.base (multiplyLeft x tail),
    show rightAddr ((multiplyStage x).called s) = _ from congrArg Region.base (multiplyRight x tail)] at actual
  rw [inputField c (by cases x <;> decide) (s := (multiplyStage x).called s) (t := s)
    (fun p h => tail.callKeepsOutside p (fun hit => c.stackShared p hit
      (.inr (.inr (.inr (.inr (.inr (.inr h))))))))] at actual
  rw [show fieldAt ((multiplyStage x).called s) (slice (stackRegion c.cpu) 240 32).base =
      fieldAt s (slice (stackRegion c.cpu) 240 32).base from localField c (by decide) (fun p h =>
    tail.dispatchKeeps p (fun hit => disjointSlices c.stackValid (by simp [stackRegion]) (by simp [stackRegion])
      (by decide) (by decide) (by decide) p ⟨hit, h⟩))] at actual
  exact actual

theorem freezeValue {base : Val} {c : Invocation base} {s out : Cpu} (x : Bool)
    (a : PowerAlignment c) (tail : FieldTail c (freezeStage x) s)
    (result : Crypto.Ed25519.Freeze.X86_64.Standard.Result (freezeCaller a x tail) out) :
    fieldAt out (localAddr c.cpu (canonicalOffset x)) =
      Crypto.Ed25519.Freeze.rfcFreeze (fieldAt s (localAddr c.cpu (looseOffset x))) := by
  let called := (freezeStage x).called s
  let input := Crypto.Ed25519.Freeze.X86_64.inputAddr called
  let dst := Crypto.Ed25519.Freeze.X86_64.resultAddr called
  have value := result.fieldValue
  change EthLib.Base.ByteOrder.ofLE (fieldAt out dst) = Crypto.Ed25519.Freeze.reference (fieldAt called input) at value
  have kept : fieldAt called (localAddr c.cpu (looseOffset x)) = fieldAt s (localAddr c.cpu (looseOffset x)) := by
    apply localField c (by cases x <;> decide)
    intro p h
    apply tail.dispatchKeeps p
    intro hit
    exact disjointSlices c.stackValid (by simp [stackRegion]) (by cases x <;> simp [stackRegion, looseOffset]) (by decide)
      (by decide) (by cases x <;> decide) p ⟨hit, h⟩
  have place : dst = localAddr c.cpu (canonicalOffset x) := congrArg Region.base (freezeDestination x tail)
  have source : input = localAddr c.cpu (looseOffset x) := congrArg Region.base (freezeSource x tail)
  rw [place, source, kept] at value
  have exactLE := congrArg (EthLib.Base.ByteOrder.toLE 32)
    (value.trans (Crypto.Ed25519.Freeze.rfcFreeze_value _).symm)
  simpa only [EthLib.Base.ByteOrder.toLE_ofLE] using exactLE

end Crypto.Ed25519.PointEncode.X86_64
