import Proofs.Ed25519Verify.X86RootDecode
import Proofs.Ed25519Verify.X86ReductionStage

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.Sign.X86_64 (LinkProfile readWord_slice shaImage_transfer)
open Crypto.Ed25519.Sign.X86_64.Encode (CodeResources Text address)
open Crypto.Ed25519.PointEncode.X86_64 (exponentRegion)
open Crypto.Ed25519.Sign.X86_64.Digest (Message)
open Native (Replay)

set_option maxRecDepth 12000

theorem transferCode {scope phys s t addr code} {events}
    (text : CodeResources scope phys s addr code) (run : Replay scope s events t)
    (stable : ∀ p, scope.shared p → ¬scope.exclusive p) : CodeResources scope phys t addr code := by
  refine { text with bytes := ?_ }
  intro j fits
  exact (congrArg UInt8.ofBitVec (run.frame _ (stable _
    (text.owned _ (caller_region_contains_offset _ text.valid j fits))))).trans (text.bytes j fits)

theorem transferEncode {base scope phys s t} {events}
    (text : Text base scope phys s) (run : Replay scope s events t)
    (stable : ∀ p, scope.shared p → ¬scope.exclusive p) : Text base scope phys t := by
  refine { text with
    encoder := transferCode text.encoder run stable
    power := transferCode text.power run stable
    multiply := transferCode text.multiply run stable
    freeze := transferCode text.freeze run stable
    exponent := ?_ }
  have word := Crypto.Ed25519.FePow.X86_64.field_eq_of_bytes t s (exponentRegion (address base)).base ?_
  · exact word.trans text.exponent
  · intro j
    exact run.frame _ (stable _ (text.expOwned _ (caller_region_contains_offset _ text.expValid j.val j.isLt)))

theorem transferMultiply {base scope s t physical} (text : Crypto.Ed25519.Sign.X86_64.Multiply.Text base scope s physical)
    {events} (run : Replay scope s events t) (exclusive : ∀ p, scope.shared p → ¬scope.exclusive p) :
    Crypto.Ed25519.Sign.X86_64.Multiply.Text base scope t physical := by
  refine { text with loaded := ⟨?_, ?_, ?_, ?_, ?_⟩, coefficientBytes := ?_ }
  · intro j fit
    exact (congrArg UInt8.ofBitVec (run.frame _ (text.writableNever _ (.inl ⟨j, fit, rfl⟩)))).trans
      (text.loaded.wrapper j fit)
  · intro j fit
    exact (congrArg UInt8.ofBitVec (run.frame _ (text.writableNever _ (.inr (.inl ⟨j, fit, rfl⟩))))).trans
      (text.loaded.add j fit)
  · intro j fit
    exact (congrArg UInt8.ofBitVec (run.frame _ (text.writableNever _ (.inr (.inr (.inl ⟨j, fit, rfl⟩)))))).trans
      (text.loaded.double j fit)
  · intro op j fit
    exact (congrArg UInt8.ofBitVec
      (run.frame _ (text.writableNever _ (.inr (.inr (.inr (.inl ⟨op, j, fit, rfl⟩))))))).trans
      (text.loaded.addField op j fit)
  · intro op j fit
    exact (congrArg UInt8.ofBitVec
      (run.frame _ (text.writableNever _ (.inr (.inr (.inr (.inr ⟨op, j, fit, rfl⟩))))))).trans
      (text.loaded.doubleField op j fit)
  · intro i
    have owned := text.coefficientOwned _ (caller_region_contains_offset _ text.coefficientValid i.val i.isLt)
    exact (congrArg UInt8.ofBitVec (run.frame _ (exclusive _ owned))).trans (text.coefficientBytes i)

theorem transferMessage {scope phys s t addr message extent} {events}
    (msg : Message scope phys s addr message extent) (run : Replay scope s events t)
    (stable : ∀ p, scope.shared p → ¬scope.exclusive p) : Message scope phys t addr message extent := by
  refine { msg with encoded := msg.encoded.preserved msg.layout msg.fits msg.valid ?_ }
  intro p h
  exact congrArg (fun b => some (none, b)) (run.frame p (stable p (msg.owned p h)))

theorem transferReduce {base scope physical s t events}
    (c : Resources base scope physical s) (run : Replay scope s events t)
    (stable : ∀ p, scope.shared p → ¬scope.exclusive p) :
    Resources base scope physical t := by
  refine { c with code := fun text => transferCode (c.code text) run stable, tableWords := ?_ }
  intro i
  have agree := readWord_slice (before := s) (after := t) c.tableValid (8 * Fin.val i : Nat)
    (by have := i.isLt; change 8 * Fin.val i + 8 ≤ 136; omega)
    (fun p h => run.frame p (stable p (c.tableOwned p h)))
  exact agree.trans (c.tableWords i)


theorem transferHash {profile base scope phys s t events}
    (text : HashText profile base scope phys s) (run : Replay scope s events t)
    (stable : ∀ p, scope.shared p → ¬scope.exclusive p) : HashText profile base scope phys t := by
  have shaFixed : ∀ p, (hashShaText profile base).Contains p → t.mem.read p = s.mem.read p :=
    fun p h => run.frame p (stable p (text.shaOwned p h))
  refine { text with wrapper := transferCode text.wrapper run stable, sha := shaImage_transfer text.sha text.shaValid shaFixed, iv := ?_, countWord := ?_ }
  · intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have atByte := caller_region_contains_offset (hashShaText profile base) text.shaValid (2560 + i.val : Nat) (by
      have := i.isLt
      change 2560 + i.val < 2624
      omega)
    rw [show hashShaBase profile base = (hashShaText profile base).base from rfl, shaFixed _ atByte,
      BitVec.ofNat_add, ← BitVec.add_assoc]
    exact text.iv i
  · have same := readWord_slice (before := s) (after := t) text.countValid 0
      (by change 8 ≤ 8; decide) (fun p h => run.frame p (stable p (text.countOwned p h)))
    exact (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using same :
      t.mem.readSize .q (hashCountRegion base).base = s.mem.readSize .q (hashCountRegion base).base).trans text.countWord

end Crypto.Ed25519.Verify.X86_64
