import Proofs.Ed25519Sign.X86RootResources
import Proofs.Ed25519ScalarReduce.X86Result

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointMul.X86_64 (scalarAt pointMulImage scalarRegion inputRegion outputRegion)
open Crypto.Ed25519.ScalarReduce.X86_64 (blockAt)
open Crypto.Ed25519.PublicKey (basePointBytes basePointBytes_formed)
open Crypto.Reference.Ed25519SignRFC (Scalar)
open Crypto.X86_64 (Event byteView byteView_read)

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem scalarAt_eq (s : Cpu) (p : Val) : scalarAt s p = blockAt s.mem p := by
  simp only [scalarAt, blockAt, Crypto.Ed25519.ScalarReduce.ARM64.blockAt, byteView_read]

theorem blockAt_bytes {m : Mem} {p : Val} {bytes : Vector UInt8 32}
    (equal : ∀ i : Fin 32, m.read (p + BitVec.ofNat 64 i.val) = bytes[i.val].toBitVec) :
    blockAt m p = bytes := by
  apply Vector.ext
  intro i h
  simp [blockAt, Crypto.Ed25519.ScalarReduce.ARM64.blockAt, byteView_read, equal ⟨i,h⟩]

theorem blockAt_agrees {m n : Mem} {p : Val}
    (held : ∀ i : Fin 32, m.read (p + BitVec.ofNat 64 i.val) = n.read (p + BitVec.ofNat 64 i.val)) :
    blockAt m p = blockAt n p := by
  apply blockAt_bytes
  intro i
  exact (held i).trans (by simp [blockAt, Crypto.Ed25519.ScalarReduce.ARM64.blockAt, byteView_read])

theorem Cursor.stackSlice {base initial s off} (r : Cursor base initial s off) (localOff n : Nat)
    (fit : 1176 + localOff ≤ 1712) :
    regionSlice (frame initial) (1176 + localOff) n = ⟨s.regs.get .rsp + BitVec.ofNat 64 localOff, n⟩ := by
  rw [show frame initial = Crypto.HMACSHA256.stackRegion (initial.regs.get .rsp) 1712 from rfl,
    Crypto.HMACSHA256.stackRegion_slice _ _ _ _ fit, r.stack]
  congr 1
  have eq : (536#64 : Val) - BitVec.ofNat 64 localOff =
      BitVec.ofNat 64 (1712 - (1176 + localOff)) := by
    have nat : 536 - localOff = 1712 - (1176 + localOff) := by omega
    rw [← nat, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
  rw [← eq]
  bv_omega

theorem dispatch_length (stage : Stage) (base sp : Val) :
    (dispatchTrace stage base sp).length = (stageSetup stage).length + 1 := by
  have len (pc : Val) (ops : List Instr) : (setupTrace pc ops).length = ops.length := by
    induction ops generalizing pc with
    | nil => rfl
    | cons i tail ih => simp [setupTrace, ih]
  simp [dispatchTrace, len]

namespace Multiply

private theorem resultCongr {left right : Scalar} {p q out : Crypto.Ed25519.PointEncode.PointBytes}
    {formed : Crypto.Ed25519.PointEncode.WellFormed p} {formed' : Crypto.Ed25519.PointEncode.WellFormed q}
    (scalar : left = right) (point : p = q) (result : Crypto.Ed25519.PointMul.Result left p out formed) :
    Crypto.Ed25519.PointMul.Result right q out formed' := by
  subst right
  subst q
  exact result

theorem baseTarget {profile base scope initial} (a : RootInput profile base scope initial) :
    canonical (address base) = true :=
  a.canonical _ (.inl (a.pointText.owned _ (.inl ⟨0, by decide +kernel, (BitVec.add_zero _).symm⟩)))

theorem childScalar {profile base scope initial s} {slot : Slot}
    (a : EntryInput profile base scope initial) (r : Cursor base initial s (stageStart slot.stage))
    (target : canonical (address base) = true) :
    scalarAt (childEntry slot.stage s) (scalarRegion (childEntry slot.stage s)).base =
      blockAt s.mem (s.regs.get .rsp + BitVec.ofNat 64 slot.scalar) := by
  have aPtr : (childEntry slot.stage s).regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 slot.scalar := (dispatch_shape slot base s r.pc r.live target).2.2.2.1
  rw [scalarAt_eq, show (scalarRegion (childEntry slot.stage s)).base = _ from aPtr]
  apply blockAt_agrees
  intro i
  have fit : 1176 + slot.scalar + 32 ≤ 1712 := by cases slot <;> decide
  have contained : (regionSlice (frame initial) (1176 + slot.scalar) 32).Contains
      (s.regs.get .rsp + BitVec.ofNat 64 slot.scalar + BitVec.ofNat 64 i.val) := by
    rw [r.stackSlice slot.scalar 32 (by omega)]
    exact caller_region_contains_offset _ (r.stackSlice slot.scalar 32 (by omega) ▸
      Crypto.HMACSHA256.regionSlice_valid _ _ _ a.frameValid fit) _ i.isLt
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  apply a.dispatchKeeps slot.stage r.stack r.pc r.live (loc.symm ▸ target)
  intro link
  exact regionSlices_disjoint _ 1168 8 _ _ a.frameValid (by omega) fit _ ⟨link, contained⟩

theorem pairedStage {profile base scope initial other s t}
    (a : RootInput profile base scope initial) (b : RootInput profile base scope other)
    (slot : Slot) {prev} (frontA : Replay scope initial prev s) (frontB : Replay scope other prev t)
    (l : Cursor base initial s (stageStart slot.stage)) (r : Cursor base other t (stageStart slot.stage))
    (sameStack : initial.regs.get .rsp = other.regs.get .rsp)
    (aScalar bScalar : Scalar)
    (aValue : blockAt s.mem (s.regs.get .rsp + BitVec.ofNat 64 slot.scalar) = aScalar)
    (bValue : blockAt t.mem (t.regs.get .rsp + BitVec.ofNat 64 slot.scalar) = bScalar) :
    ∃ u v events, Replay scope s events u ∧ Replay scope t events v ∧
      events.length ≤ 878696 ∧
      Cursor base initial u (stageSite slot.stage + 5) ∧ Cursor base other v (stageSite slot.stage + 5) ∧
      Crypto.Ed25519.PointMul.Result aScalar basePointBytes (pointAt u (u.regs.get .rsp + 352#64)) basePointBytes_formed ∧
      Crypto.Ed25519.PointMul.Result bScalar basePointBytes (pointAt v (v.regs.get .rsp + 352#64)) basePointBytes_formed ∧
      (∀ p, ¬(regionSlice (frame initial) 8 1160).Contains p → ¬(regionSlice (frame initial) 1168 8).Contains p →
        ¬(regionSlice (frame initial) 1528 128).Contains p → u.mem.read p = s.mem.read p) ∧
      (∀ p, ¬(regionSlice (frame other) 8 1160).Contains p → ¬(regionSlice (frame other) 1168 8).Contains p →
        ¬(regionSlice (frame other) 1528 128).Contains p → v.mem.read p = t.mem.read p) := by
  have target := baseTarget a
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  obtain ⟨dispatchA, returnA⟩ := a.toEntryInput.runDispatch slot.stage frontA l.stack l.pc l.live (loc.symm ▸ target)
  obtain ⟨dispatchB, returnB⟩ := b.toEntryInput.runDispatch slot.stage frontB r.stack r.pc r.live (loc.symm ▸ target)
  let textA := a.pointText.transfer (frontA.append dispatchA) a.sharedStable
  let textB := b.pointText.transfer (frontB.append dispatchB) b.sharedStable
  let pointA := a.point.transfer (frontA.append dispatchA) a.sharedStable
  let pointB := b.point.transfer (frontB.append dispatchB) b.sharedStable
  have sp := l.sameStack r sameStack
  obtain ⟨u, v, events, execA, execB, bounded, outA, outB⟩ :=
    pairedChild a.toEntryInput b.toEntryInput slot s t l.stack r.stack sp l.pc r.pc l.live r.live
      target returnA returnB textA textB pointA pointB
  have sameDispatch : dispatchTrace slot.stage base (s.regs.get .rsp) =
      dispatchTrace slot.stage base (t.regs.get .rsp) := by rw [sp]
  have cost : (dispatchTrace slot.stage base (s.regs.get .rsp)).length ≤ 5 := by
    rw [dispatch_length]; cases slot <;> decide +kernel
  have apart {initial p : _} (c : EntryInput profile base scope initial)
      (inside : (savedArea initial).Contains p) (off n : Nat) (fit : off+n ≤ 1664) :
      ¬(regionSlice (frame initial) off n).Contains p :=
    fun h => regionSlices_disjoint _ off n 1664 48 c.frameValid fit
      (by change 1664+48 ≤ 1712; decide) p ⟨h, inside⟩
  have values {initial s u} (a : EntryInput profile base scope initial) (c : Cursor base initial s (stageStart slot.stage))
      (link : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
        base + BitVec.ofNat 64 (stageSite slot.stage + 5))
      (text : Text base scope (childEntry slot.stage s) a.physical)
      (point : BasePoint base scope (childEntry slot.stage s) a.physical) (scalar : Scalar)
      (number : blockAt s.mem (s.regs.get .rsp + BitVec.ofNat 64 slot.scalar) = scalar)
      (done : Completed slot initial s u (childCall a slot s c.stack c.pc c.live target link text point)) :
      Crypto.Ed25519.PointMul.Result scalar basePointBytes (pointAt u (u.regs.get .rsp + 352#64)) basePointBytes_formed := by
    have shape := dispatch_shape slot base s c.pc c.live target
    have raw := done.result.result
    have input : pointAt (childEntry slot.stage s) (inputRegion (childEntry slot.stage s)).base = basePointBytes := by
      apply Vector.ext
      intro i h
      simpa only [pointAt, Vector.getElem_ofFn, show (inputRegion (childEntry slot.stage s)).base = _ from shape.2.2.2.2.1]
        using point.bytes ⟨i,h⟩
    change Crypto.Ed25519.PointMul.Result
      (scalarAt (childEntry slot.stage s) (scalarRegion (childEntry slot.stage s)).base)
      (pointAt (childEntry slot.stage s) (inputRegion (childEntry slot.stage s)).base)
      (pointAt u (outputRegion (childEntry slot.stage s)).base) _ at raw
    rw [done.stack, ← show (outputRegion (childEntry slot.stage s)).base = _ from shape.2.2.2.2.2]
    have scalarValue := (childScalar (slot := slot) a c target).trans number
    exact resultCongr scalarValue input raw
  have keepA (p : Val) (h1 : ¬(regionSlice (frame initial) 8 1160).Contains p)
      (h2 : ¬(regionSlice (frame initial) 1168 8).Contains p)
      (h3 : ¬(regionSlice (frame initial) 1528 128).Contains p) : u.mem.read p = s.mem.read p :=
    (outA.workingFrame p h1 h3).trans
    (a.toEntryInput.dispatchKeeps slot.stage l.stack l.pc l.live (loc.symm ▸ target) p h2)
  have keepB (p : Val) (h1 : ¬(regionSlice (frame other) 8 1160).Contains p)
      (h2 : ¬(regionSlice (frame other) 1168 8).Contains p)
      (h3 : ¬(regionSlice (frame other) 1528 128).Contains p) : v.mem.read p = t.mem.read p :=
    (outB.workingFrame p h1 h3).trans
    (b.toEntryInput.dispatchKeeps slot.stage r.stack r.pc r.live (loc.symm ▸ target) p h2)
  refine ⟨u, v, _, dispatchA.append execA, (sameDispatch.symm ▸ dispatchB).append execB,
    by simp only [List.length_append]; omega,
    l.next outA.pc outA.live outA.stack outA.saved (fun p h => keepA p
      (apart a.toEntryInput h 8 1160 (by decide)) (apart a.toEntryInput h 1168 8 (by decide))
      (apart a.toEntryInput h 1528 128 (by decide))),
    r.next outB.pc outB.live outB.stack outB.saved (fun p h => keepB p
      (apart b.toEntryInput h 8 1160 (by decide)) (apart b.toEntryInput h 1168 8 (by decide))
      (apart b.toEntryInput h 1528 128 (by decide))),
    values a.toEntryInput l returnA textA pointA aScalar aValue outA,
    values b.toEntryInput r returnB textB pointB bScalar bValue outB, keepA, keepB⟩

#print axioms pairedStage

end Multiply
end Crypto.Ed25519.Sign.X86_64
