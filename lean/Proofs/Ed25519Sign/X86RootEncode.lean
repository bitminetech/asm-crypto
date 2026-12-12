import Proofs.Ed25519Sign.X86RootMultiply

namespace Crypto.Ed25519.Sign.X86_64.Encode

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointEncode.X86_64 (pointAt borrow stackRegion outputRegion inputRegion)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PublicKey (basePointBytes basePointBytes_formed)
open Crypto.Ed25519.ScalarReduce.X86_64 (blockAt blockAt_words)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.Ed25519.PointMul (Result)
open Crypto.Reference.Ed25519SignRFC (Scalar encodeMultiple)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X86_64 (Event)

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem encodedBlock (s : Cpu) (p : Val) : fieldAt s p = blockAt s.mem p := by
  unfold fieldAt
  rw [blockAt_words, ← EthLib.Base.ByteOrder.toLE_ofLE (memoryWords s p).bytes, Crypto.X25519.Add.ofLE_words]
  rfl

theorem baseTarget {profile base scope initial} (a : RootInput profile base scope initial) :
    canonical (address base) = true :=
  destination_target a.toEntryInput a.encodeText.encoder (by decide +kernel)

theorem childPoint {profile base scope initial s} {slot : Slot}
    (a : EntryInput profile base scope initial) (r : Cursor base initial s (stageStart slot.stage))
    (target : canonical (address base) = true) :
    pointAt (childEntry slot.stage s) = Crypto.Ed25519.PointAdd.X86_64.pointAt s (s.regs.get .rsp + 352#64) := by
  have shape := dispatch_shape slot base s r.pc r.live target
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  apply Vector.ext
  intro i h
  simp only [pointAt, Crypto.Ed25519.PointAdd.X86_64.pointAt, Vector.getElem_ofFn,
    show (inputRegion (childEntry slot.stage s)).base = _ from shape.2.2.2.1]
  congr 1
  apply a.dispatchKeeps slot.stage r.stack r.pc r.live (loc.symm ▸ target)
  intro link
  have asSlice : regionSlice (frame initial) 1528 128 = (⟨s.regs.get .rsp + 352#64, 128⟩ : Region) :=
    r.stackSlice 352 128 (by decide)
  have cell := caller_region_contains_offset _ (asSlice ▸ regionSlice_valid _ 1528 128 a.frameValid
    (by change 1656 ≤ 1712; decide)) i h
  exact regionSlices_disjoint _ 1168 8 1528 128 a.frameValid (by decide)
    (by change 1656 ≤ 1712; decide) _ ⟨link, asSlice.symm ▸ cell⟩

theorem pairedStage {profile base scope initial other s t}
    (a : RootInput profile base scope initial) (b : RootInput profile base scope other)
    (slot : Slot) {prev} (frontA : Replay scope initial prev s) (frontB : Replay scope other prev t)
    (l : Cursor base initial s (stageStart slot.stage)) (r : Cursor base other t (stageStart slot.stage))
    (sameStack : initial.regs.get .rsp = other.regs.get .rsp)
    (aScalar bScalar : Scalar)
    (aValue : Result aScalar basePointBytes (Crypto.Ed25519.PointAdd.X86_64.pointAt s (s.regs.get .rsp + 352#64))
      basePointBytes_formed)
    (bValue : Result bScalar basePointBytes (Crypto.Ed25519.PointAdd.X86_64.pointAt t (t.regs.get .rsp + 352#64))
      basePointBytes_formed) :
    ∃ u v events, Replay scope s events u ∧ Replay scope t events v ∧
      events.length ≤ Crypto.Ed25519.PointEncode.X86_64.instructionBound + 3 ∧
      Cursor base initial u (stageSite slot.stage + 5) ∧ Cursor base other v (stageSite slot.stage + 5) ∧
      blockAt u.mem (u.regs.get .rsp + BitVec.ofNat 64 slot.dest) = encodeMultiple aScalar ∧
      blockAt v.mem (v.regs.get .rsp + BitVec.ofNat 64 slot.dest) = encodeMultiple bScalar ∧
      (∀ p, ¬(regionSlice (frame initial) 776 392).Contains p → ¬(regionSlice (frame initial) 1168 8).Contains p →
        ¬(regionSlice (frame initial) (1176 + slot.dest) 32).Contains p → u.mem.read p = s.mem.read p) ∧
      (∀ p, ¬(regionSlice (frame other) 776 392).Contains p → ¬(regionSlice (frame other) 1168 8).Contains p →
        ¬(regionSlice (frame other) (1176 + slot.dest) 32).Contains p → v.mem.read p = t.mem.read p) := by
  have target := baseTarget a
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  obtain ⟨dispatchA, returnA⟩ := a.toEntryInput.runDispatch slot.stage frontA l.stack l.pc l.live (loc.symm ▸ target)
  obtain ⟨dispatchB, returnB⟩ := b.toEntryInput.runDispatch slot.stage frontB r.stack r.pc r.live (loc.symm ▸ target)
  let textA := a.encodeText.transfer (frontA.append dispatchA) a.sharedStable
  let textB := b.encodeText.transfer (frontB.append dispatchB) b.sharedStable
  have inputA := childPoint a.toEntryInput l target
  have inputB := childPoint b.toEntryInput r target
  have actualA : Result aScalar basePointBytes (pointAt (childEntry slot.stage s)) basePointBytes_formed :=
    inputA.symm ▸ aValue
  have actualB : Result bScalar basePointBytes (pointAt (childEntry slot.stage t)) basePointBytes_formed :=
    inputB.symm ▸ bValue
  have formedA : WellFormed (pointAt (childEntry slot.stage s)) := by obtain ⟨h, _⟩ := actualA; exact h
  have formedB : WellFormed (pointAt (childEntry slot.stage t)) := by obtain ⟨h, _⟩ := actualB; exact h
  have sp := l.sameStack r sameStack
  obtain ⟨u, v, events, execA, execB, bounded, outA, outB⟩ :=
    pairedChild a.toEntryInput b.toEntryInput slot s t l.stack r.stack sp l.pc r.pc l.live r.live
      target returnA returnB textA textB formedA formedB
  have sameDispatch : dispatchTrace slot.stage base (s.regs.get .rsp) =
      dispatchTrace slot.stage base (t.regs.get .rsp) := by rw [sp]
  have cost : (dispatchTrace slot.stage base (s.regs.get .rsp)).length ≤ 3 := by
    rw [dispatch_length]; cases slot <;> decide +kernel
  have apart {initial p} (c : EntryInput profile base scope initial)
      (inside : (savedArea initial).Contains p) (off n : Nat) (fit : off+n ≤ 1664) :
      ¬(regionSlice (frame initial) off n).Contains p :=
    fun h => regionSlices_disjoint _ off n 1664 48 c.frameValid fit
      (by change 1664+48 ≤ 1712; decide) p ⟨h, inside⟩
  have geomA := regions slot base initial s l.stack l.pc l.live target
  have geomB := regions slot base other t r.stack r.pc r.live target
  have keepA (p : Val) (x : ¬(regionSlice (frame initial) 776 392).Contains p)
      (y : ¬(regionSlice (frame initial) 1168 8).Contains p)
      (z : ¬(regionSlice (frame initial) (1176 + slot.dest) 32).Contains p) :
      u.mem.read p = s.mem.read p :=
    (outA.memory p (fun h => h.elim (fun h => x (geomA.1 ▸ h)) (fun h => z (geomA.2.2.2 ▸ h)))).trans
      (a.toEntryInput.dispatchKeeps slot.stage l.stack l.pc l.live (loc.symm ▸ target) p y)
  have keepB (p : Val) (x : ¬(regionSlice (frame other) 776 392).Contains p)
      (y : ¬(regionSlice (frame other) 1168 8).Contains p)
      (z : ¬(regionSlice (frame other) (1176 + slot.dest) 32).Contains p) :
      v.mem.read p = t.mem.read p :=
    (outB.memory p (fun h => h.elim (fun h => x (geomB.1 ▸ h)) (fun h => z (geomB.2.2.2 ▸ h)))).trans
      (b.toEntryInput.dispatchKeeps slot.stage r.stack r.pc r.live (loc.symm ▸ target) p y)
  have destFit : 1176 + slot.dest + 32 ≤ 1664 := by cases slot <;> decide
  refine ⟨u, v, _, dispatchA.append execA, (sameDispatch.symm ▸ dispatchB).append execB,
    by simp only [List.length_append]; omega,
    l.next outA.pc outA.live outA.stack outA.saved (fun p h => keepA p
      (apart a.toEntryInput h _ _ (by decide)) (apart a.toEntryInput h _ _ (by decide))
      (apart a.toEntryInput h _ _ destFit)),
    r.next outB.pc outB.live outB.stack outB.saved (fun p h => keepB p
      (apart b.toEntryInput h _ _ (by decide)) (apart b.toEntryInput h _ _ (by decide))
      (apart b.toEntryInput h _ _ destFit)), ?_, ?_, keepA, keepB⟩
  · rw [outA.stack, ← encodedBlock, ← (dispatch_shape slot base s l.pc l.live target).2.2.2.2]
    exact outA.rfc aScalar actualA
  · rw [outB.stack, ← encodedBlock, ← (dispatch_shape slot base t r.pc r.live target).2.2.2.2]
    exact outB.rfc bScalar actualB

#print axioms pairedStage

end Crypto.Ed25519.Sign.X86_64.Encode
