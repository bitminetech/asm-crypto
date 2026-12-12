import Proofs.Ed25519Sign.X86RootMultiply

namespace Crypto.Ed25519.Sign.X86_64.Digest

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event)
open Crypto.Reference.Ed25519HashRFC (reference)
open Crypto.Ed25519.Hash.X86_64 (openingFrame outputRegion)
open Crypto.Ed25519.ScalarReduce.X86_64 (blockAt)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def writes (slot : Slot) (initial : Cpu) (p : Val) : Prop :=
  (regionSlice (frame initial) 64 1104).Contains p ∨
  (regionSlice (frame initial) 1168 8).Contains p ∨
  (regionSlice (frame initial) (1176 + slot.dest) 64).Contains p

def digestAt (slot : Slot) (s : Cpu) : Vector UInt8 64 :=
  blockAt s.mem (s.regs.get .rsp + BitVec.ofNat 64 slot.dest) ++
    blockAt s.mem (s.regs.get .rsp + BitVec.ofNat 64 slot.dest + 32#64)

theorem baseTarget {profile base scope initial} (a : RootInput profile base scope initial) :
    canonical (address base) = true :=
  destination_target a.toEntryInput a.digestText.wrapper (by cases profile <;> decide +kernel)

def stageReady {profile base scope initial s prev} {slot : Slot}
    (a : RootInput profile base scope initial) (r : Cursor base initial s (stageStart slot.stage))
    (target : canonical (address base) = true)
    (front : Replay scope initial prev (childEntry slot.stage s))
    (link : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
      base + BitVec.ofNat 64 (stageSite slot.stage + 5))
    (pref : ByteArray) (size : pref.size = 8 * slot.words)
    (data : ∀ i : Fin pref.size,
      s.mem.read (s.regs.get .rsp + BitVec.ofNat 64 slot.prefix + BitVec.ofNat 64 i.val) = pref[i.val]!.toBitVec) :
    Ready a.toEntryInput slot s := by
  refine ⟨r.stack, r.pc, r.live, target, link, a.digestText.transfer front a.sharedStable,
    a.message, a.extent, ?_, pref, size, ?_, ?_⟩
  · rw [r.message]; exact a.descriptor.transfer front a.sharedStable
  · intro i
    have loc : childBase base slot.stage = address base := by cases slot <;> rfl
    rw [a.toEntryInput.dispatchKeeps slot.stage r.stack r.pc r.live (loc.symm ▸ target)]
    · exact data i
    · intro link
      have dim : pref.size = slot.prefix := size.trans slot.prefixSize.symm
      have fit : 1176 + slot.prefix + slot.prefix ≤ 1712 := by cases slot <;> decide
      have slice := r.stackSlice slot.prefix slot.prefix (by omega)
      have extent : (⟨s.regs.get .rsp + BitVec.ofNat 64 slot.prefix, slot.prefix⟩ : Region).Valid :=
        slice ▸ regionSlice_valid _ _ _ a.frameValid fit
      have cell := caller_region_contains_offset _ extent i.val (by rw [← dim]; exact i.isLt)
      exact regionSlices_disjoint _ 1168 8 _ _ a.frameValid (by omega) fit _ ⟨link, slice.symm ▸ cell⟩
  · have fit : 8 * slot.words ≤ 64 := by cases slot <;> decide
    rw [size]
    exact (Nat.add_le_add_right fit _).trans_lt a.hashRange

attribute [local irreducible] Crypto.Reference.Ed25519HashRFC.reference

theorem completedStage {profile base scope initial s out} {slot : Slot}
    (a : EntryInput profile base scope initial) (r : Cursor base initial s (stageStart slot.stage))
    (c : Ready a slot s) (done : Completed c out) :
    Cursor base initial out (stageSite slot.stage + 5) ∧
      digestAt slot out = (reference c.prefixBytes c.message.bytes).2 ∧
      ∀ p, ¬writes slot initial p → out.mem.read p = s.mem.read p := by
  have geom := regions slot base initial s c.parentStack c.pc c.live c.target
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  have keep (p : Val) (outside : ¬writes slot initial p) : out.mem.read p = s.mem.read p := by
    refine (done.frame p ?_).trans (a.dispatchKeeps slot.stage r.stack r.pc r.live (loc.symm ▸ c.target) p ?_)
    · intro h
      change (openingFrame (childEntry slot.stage s)).Contains p ∨
        (outputRegion (childEntry slot.stage s)).Contains p at h
      rcases h with h | h
      · exact outside (.inl (geom.1 ▸ h))
      · exact outside (.inr (.inr (geom.2.2.2.2 ▸ h)))
    · exact fun link => outside (.inr (.inl link))
  have fit : 1176 + slot.dest + 64 ≤ 1664 := by cases slot <;> decide
  have preserves (p : Val) (saved : (savedArea initial).Contains p) : out.mem.read p = s.mem.read p := by
    apply keep
    have dis (off n : Nat) (fit : off + n ≤ 1664) (h : (regionSlice (frame initial) off n).Contains p) : False :=
      regionSlices_disjoint _ off n 1664 48 a.frameValid fit (by change 1712 ≤ 1712; decide) p ⟨h, saved⟩
    rintro (h | h | h)
    · exact dis 64 1104 (by decide) h
    · exact dis 1168 8 (by decide) h
    · exact dis _ 64 fit h
  refine ⟨r.next done.pc done.result.live done.stack done.saved preserves, ?_, keep⟩
  set p := s.regs.get .rsp + BitVec.ofNat 64 slot.dest
  have reads (i : Fin 64) : out.mem.read (p + BitVec.ofNat 64 i.val) =
      (reference c.prefixBytes c.message.bytes).2[i.val].toBitVec := by
    rw [show p = c.call.cpu.regs.get .rcx from (dispatch_shape slot base s c.pc c.live c.target).2.2.2.2.2.2.symm]
    exact done.result.digest i
  unfold digestAt
  rw [done.stack]
  simp only [← show p = s.regs.get .rsp + BitVec.ofNat 64 slot.dest from rfl]
  apply Vector.ext
  intro i fits
  by_cases low : i < 32
  · rw [Vector.getElem_append_left low]
    simpa only [blockAt, Crypto.Ed25519.ScalarReduce.ARM64.blockAt, Vector.getElem_ofFn,
      Crypto.X86_64.byteView_read, UInt8.ofBitVec_toBitVec] using congrArg UInt8.ofBitVec (reads ⟨i, fits⟩)
  · rw [Vector.getElem_append_right fits (by omega : 32 ≤ i)]
    simp only [blockAt, Crypto.Ed25519.ScalarReduce.ARM64.blockAt, Vector.getElem_ofFn, Crypto.X86_64.byteView_read]
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add,
      show 32 + (i - 32) = i by omega]
    simpa only [UInt8.ofBitVec_toBitVec] using congrArg UInt8.ofBitVec (reads ⟨i, fits⟩)

theorem pairedStage {profile base scope initial other s t}
    (a : RootInput profile base scope initial) (b : RootInput profile base scope other)
    (slot : Slot) {prev} (frontA : Replay scope initial prev s) (frontB : Replay scope other prev t)
    (l : Cursor base initial s (stageStart slot.stage)) (r : Cursor base other t (stageStart slot.stage))
    (sameStack : initial.regs.get .rsp = other.regs.get .rsp)
    (sameDescriptor : initial.regs.get .rsi = other.regs.get .rsi)
    (offset : a.message.offset = b.message.offset) (count : a.message.bytes.size = b.message.bytes.size)
    (prefA prefB : ByteArray) (sizeA : prefA.size = 8 * slot.words) (sizeB : prefB.size = 8 * slot.words)
    (dataA : ∀ i : Fin prefA.size, s.mem.read (s.regs.get .rsp + BitVec.ofNat 64 slot.prefix + BitVec.ofNat 64 i.val) =
      prefA[i.val]!.toBitVec)
    (dataB : ∀ i : Fin prefB.size, t.mem.read (t.regs.get .rsp + BitVec.ofNat 64 slot.prefix + BitVec.ofNat 64 i.val) =
      prefB[i.val]!.toBitVec) :
    ∃ u v events, Replay scope s events u ∧ Replay scope t events v ∧
      events.length ≤ 13000 * a.message.bytes.size + 930006 ∧
      Cursor base initial u (stageSite slot.stage + 5) ∧ Cursor base other v (stageSite slot.stage + 5) ∧
      digestAt slot u = (reference prefA a.message.bytes).2 ∧
      digestAt slot v = (reference prefB b.message.bytes).2 ∧
      (∀ p, ¬writes slot initial p → u.mem.read p = s.mem.read p) ∧
      (∀ p, ¬writes slot other p → v.mem.read p = t.mem.read p) := by
  have target := baseTarget a
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  obtain ⟨dispatchA, returnA⟩ := a.toEntryInput.runDispatch slot.stage frontA l.stack l.pc l.live (loc.symm ▸ target)
  obtain ⟨dispatchB, returnB⟩ := b.toEntryInput.runDispatch slot.stage frontB r.stack r.pc r.live (loc.symm ▸ target)
  let ca := stageReady a l target (frontA.append dispatchA) returnA prefA sizeA dataA
  let cb := stageReady b r target (frontB.append dispatchB) returnB prefB sizeB dataB
  have sp := l.sameStack r sameStack
  have msg : s.regs.get .rbx = t.regs.get .rbx := l.message.trans (sameDescriptor.trans r.message.symm)
  obtain ⟨u, v, events, execA, execB, work, outA, outB⟩ := pairedChild ca cb sp msg offset count
  have sameDispatch : dispatchTrace slot.stage base (s.regs.get .rsp) =
      dispatchTrace slot.stage base (t.regs.get .rsp) := by rw [sp]
  have cost : (dispatchTrace slot.stage base (s.regs.get .rsp)).length ≤ 6 := by
    rw [dispatch_length]; cases slot <;> decide +kernel
  have countA : events.length ≤ 13000 * a.message.bytes.size + 930000 := work
  obtain ⟨cursorA, valueA, keepA⟩ := completedStage _ l ca outA
  obtain ⟨cursorB, valueB, keepB⟩ := completedStage _ r cb outB
  exact ⟨u, v, _, dispatchA.append execA, (sameDispatch.symm ▸ dispatchB).append execB,
    by simp only [List.length_append]; omega, cursorA, cursorB, valueA, valueB, keepA, keepB⟩

#print axioms pairedStage

end Crypto.Ed25519.Sign.X86_64.Digest
