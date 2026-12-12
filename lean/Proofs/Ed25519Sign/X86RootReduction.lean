import Proofs.Ed25519Sign.X86RootDigest

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.ScalarReduce.X86_64 (blockAt)
open Crypto.Keccak256 (byteLength)

def localBlock (s : Cpu) (off : Nat) := blockAt s.mem (s.regs.get .rsp + BitVec.ofNat 64 off)

theorem Cursor.inBlock {profile base scope initial s off}
    (a : EntryInput profile base scope initial) (r : Cursor base initial s off) (pos : Nat)
    (fit : 1176 + pos + 32 ≤ 1712) (i : Fin 32) :
    (regionSlice (frame initial) (1176 + pos) 32).Contains
      (s.regs.get .rsp + BitVec.ofNat 64 pos + BitVec.ofNat 64 i.val) := by
  have slice := r.stackSlice pos 32 (by omega)
  rw [slice]
  exact caller_region_contains_offset _ (slice ▸ regionSlice_valid _ _ _ a.frameValid fit) _ i.isLt

theorem Cursor.keepsBlock {profile base scope initial s out off}
    (a : EntryInput profile base scope initial) (r : Cursor base initial s off)
    (stack : out.regs.get .rsp = s.regs.get .rsp) (pos : Nat)
    (fit : 1176 + pos + 32 ≤ 1712)
    (kept : ∀ p, (regionSlice (frame initial) (1176 + pos) 32).Contains p →
      out.mem.read p = s.mem.read p) :
    localBlock out pos = localBlock s pos := by
  unfold localBlock
  rw [stack]
  exact blockAt_agrees (fun i => kept _ (r.inBlock a pos fit i))

theorem Cursor.blockDisjoint {profile base scope initial s off}
    (a : EntryInput profile base scope initial) (r : Cursor base initial s off)
    (pos off' n : Nat) (fit : 1176 + pos + 32 ≤ 1712) (fit' : off' + n ≤ 1712)
    (ordered : 1176 + pos + 32 ≤ off' ∨ off' + n ≤ 1176 + pos)
    (p : Val) (atBlock : (regionSlice (frame initial) (1176 + pos) 32).Contains p) :
    ¬(regionSlice (frame initial) off' n).Contains p := by
  intro h
  rcases ordered with k | k
  · exact regionSlices_disjoint _ _ _ _ _ a.frameValid k fit' p ⟨atBlock, h⟩
  · exact regionSlices_disjoint _ _ _ _ _ a.frameValid k fit p ⟨h, atBlock⟩

namespace Reduction

open Crypto.Ed25519.ScalarReduce.X86_64 (inputAt inputRegion outputRegion scratchRegion)
open Crypto.Ed25519.ScalarReduce (reference)

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def Slot.hash : Slot → Digest.Slot
  | .nonce => .nonce
  | .challenge => .challenge

theorem Slot.hashDest (slot : Slot) : slot.hash.dest = slot.digest := by cases slot <;> rfl

def writes (slot : Slot) (initial : Cpu) (p : Val) : Prop :=
  (regionSlice (frame initial) 928 240).Contains p ∨
  (regionSlice (frame initial) 1168 8).Contains p ∨
  (regionSlice (frame initial) (1176 + slot.dest) 32).Contains p

theorem baseTarget {profile base scope initial} (a : RootInput profile base scope initial) :
    canonical (address base) = true :=
  destination_target a.toEntryInput (a.scalarText.code .entry) (by decide +kernel)

attribute [local irreducible] Ready.call

theorem inputValue {profile base scope initial s} {slot : Slot}
    (a : EntryInput profile base scope initial) (r : Cursor base initial s (stageStart slot.stage))
    (c : Ready a slot s) : inputAt c.call.cpu = Digest.digestAt slot.hash s := by
  rw [Ready.cpu, inputAt, Digest.digestAt, slot.hashDest]
  have shape := dispatch_shape slot base s c.pc c.live c.target
  rw [show (inputRegion (childEntry slot.stage s)).base = _ from shape.2.2.2.1]
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  have fit : 1176 + slot.digest + 64 ≤ 1712 := by cases slot <;> decide
  have slice := r.stackSlice slot.digest 64 (by omega)
  have keeps (i : Nat) (inside : i < 64) :
      (childEntry slot.stage s).mem.read (s.regs.get .rsp + BitVec.ofNat 64 slot.digest + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.get .rsp + BitVec.ofNat 64 slot.digest + BitVec.ofNat 64 i) := by
    apply a.dispatchKeeps slot.stage r.stack r.pc r.live (loc.symm ▸ c.target)
    intro link
    have extent : (⟨s.regs.get .rsp + BitVec.ofNat 64 slot.digest, 64⟩ : Region).Valid :=
      slice ▸ regionSlice_valid _ _ _ a.frameValid fit
    have cell : (regionSlice (frame initial) (1176 + slot.digest) 64).Contains
        (s.regs.get .rsp + BitVec.ofNat 64 slot.digest + BitVec.ofNat 64 i) := by
      rw [slice]
      exact caller_region_contains_offset _ extent i inside
    exact regionSlices_disjoint _ 1168 8 _ _ a.frameValid (by omega) fit _ ⟨link, cell⟩
  apply congrArg₂ (fun x y : Vector UInt8 32 => x ++ y)
  · exact blockAt_agrees (fun i => keeps i.val (by have := i.isLt; omega))
  · apply blockAt_agrees
    intro i
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
    exact keeps (32 + i.val) (by have := i.isLt; omega)

theorem completedStage {profile base scope initial s out} {slot : Slot}
    (a : EntryInput profile base scope initial) (r : Cursor base initial s (stageStart slot.stage))
    (c : Ready a slot s) (done : Completed c out) :
    Cursor base initial out (stageSite slot.stage + 5) ∧
      localBlock out slot.dest = reference (Digest.digestAt slot.hash s) ∧
      ∀ p, ¬writes slot initial p → out.mem.read p = s.mem.read p := by
  have geom := regions slot base initial s c.parentStack c.pc c.live c.target
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  have keep (p : Val) (outside : ¬writes slot initial p) : out.mem.read p = s.mem.read p := by
    have raw := done.frame p
    rw [Ready.cpu] at raw
    refine (raw ?_).trans (a.dispatchKeeps slot.stage r.stack r.pc r.live (loc.symm ▸ c.target) p ?_)
    · rintro (h | h)
      · exact outside (.inl (geom.1 ▸ h))
      · exact outside (.inr (.inr (geom.2.2.2 ▸ h)))
    · exact fun link => outside (.inr (.inl link))
  have fit : 1176 + slot.dest + 32 ≤ 1664 := by cases slot <;> decide
  have preserves (p : Val) (saved : (savedArea initial).Contains p) : out.mem.read p = s.mem.read p := by
    apply keep
    have dis (off n : Nat) (fit : off + n ≤ 1664) (h : (regionSlice (frame initial) off n).Contains p) : False :=
      regionSlices_disjoint _ off n 1664 48 a.frameValid fit (by change 1712 ≤ 1712; decide) p ⟨h, saved⟩
    rintro (h | h | h)
    · exact dis 928 240 (by decide) h
    · exact dis 1168 8 (by decide) h
    · exact dis _ 32 fit h
  refine ⟨r.next done.pc done.result.live done.stack done.saved preserves, ?_, keep⟩
  have value : blockAt out.mem (outputRegion c.call.cpu).base = reference (inputAt c.call.cpu) := done.result.bytes
  rw [inputValue a r c, Ready.cpu] at value
  unfold localBlock
  rw [done.stack, ← (dispatch_shape slot base s c.pc c.live c.target).2.2.2.2]
  exact value

theorem pairedStage {profile base scope initial other s t}
    (a : RootInput profile base scope initial) (b : RootInput profile base scope other)
    (slot : Slot) {prev} (frontA : Replay scope initial prev s) (frontB : Replay scope other prev t)
    (l : Cursor base initial s (stageStart slot.stage)) (r : Cursor base other t (stageStart slot.stage))
    (sameStack : initial.regs.get .rsp = other.regs.get .rsp) :
    ∃ u v events, Replay scope s events u ∧ Replay scope t events v ∧
      events.length ≤ 1000 ∧
      Cursor base initial u (stageSite slot.stage + 5) ∧ Cursor base other v (stageSite slot.stage + 5) ∧
      localBlock u slot.dest = reference (Digest.digestAt slot.hash s) ∧
      localBlock v slot.dest = reference (Digest.digestAt slot.hash t) ∧
      (∀ p, ¬writes slot initial p → u.mem.read p = s.mem.read p) ∧
      (∀ p, ¬writes slot other p → v.mem.read p = t.mem.read p) := by
  have target := baseTarget a
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  obtain ⟨dispatchA, returnA⟩ := a.toEntryInput.runDispatch slot.stage frontA l.stack l.pc l.live (loc.symm ▸ target)
  obtain ⟨dispatchB, returnB⟩ := b.toEntryInput.runDispatch slot.stage frontB r.stack r.pc r.live (loc.symm ▸ target)
  let ca : Ready a.toEntryInput slot s :=
    ⟨l.stack, l.pc, l.live, target, returnA, a.scalarText.transfer (frontA.append dispatchA) a.sharedStable⟩
  let cb : Ready b.toEntryInput slot t :=
    ⟨r.stack, r.pc, r.live, target, returnB, b.scalarText.transfer (frontB.append dispatchB) b.sharedStable⟩
  have sp := l.sameStack r sameStack
  obtain ⟨u, v, events, execA, execB, work, outA, outB⟩ := pairedChild ca cb sp
  have sameDispatch : dispatchTrace slot.stage base (s.regs.get .rsp) =
      dispatchTrace slot.stage base (t.regs.get .rsp) := by rw [sp]
  have cost : (dispatchTrace slot.stage base (s.regs.get .rsp)).length ≤ 3 := by
    rw [dispatch_length]; cases slot <;> decide +kernel
  have count : events.length ≤ 997 := by rw [work]; decide +kernel
  obtain ⟨cursorA, valueA, keepA⟩ := completedStage _ l ca outA
  obtain ⟨cursorB, valueB, keepB⟩ := completedStage _ r cb outB
  have enterA : Replay scope s (dispatchTrace slot.stage base (s.regs.get .rsp)) ca.call.cpu := by
    rw [Ready.cpu]; exact dispatchA
  have enterB : Replay scope t (dispatchTrace slot.stage base (s.regs.get .rsp)) cb.call.cpu := by
    rw [Ready.cpu, sameDispatch]; exact dispatchB
  exact ⟨u, v, _, enterA.append execA, enterB.append execB,
    by simp only [List.length_append]; omega, cursorA, cursorB, valueA, valueB, keepA, keepB⟩

#print axioms pairedStage

end Reduction
end Crypto.Ed25519.Sign.X86_64
