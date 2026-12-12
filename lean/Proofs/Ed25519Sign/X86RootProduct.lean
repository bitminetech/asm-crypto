import Proofs.Ed25519Sign.X86RootScalarValues

namespace Crypto.Ed25519.Sign.X86_64.Product

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.Ed25519.ScalarReduce.X86_64 (blockAt blockAt_words)
open Crypto.Ed25519.ScalarMul.X86_64 (leftRegion rightRegion resultRegion tableRegion encoded expected callScope)
open Crypto.Ed25519.ScalarMul (rfcMontgomery generic_at_order)
open Crypto.Ed25519.ScalarAdd (order)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE)

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def writes (slot : Slot) (initial : Cpu) (p : Val) : Prop :=
  (regionSlice (frame initial) 1120 48).Contains p ∨
  (regionSlice (frame initial) 1168 8).Contains p ∨
  (regionSlice (frame initial) (1176 + slot.dest) 32).Contains p

def rightBytes (slot : Slot) (s : Cpu) : Vector UInt8 32 :=
  match slot with
  | .challenge => localBlock s 288
  | .unscale => montgomeryR2

theorem baseTarget {profile base scope initial} (a : RootInput profile base scope initial) :
    canonical (address base) = true := by
  have t := a.scalarText.code .multiply
  rw [code_place base] at t
  exact destination_target a.toEntryInput t (by decide +kernel)

def stageReady {profile base scope initial s prev} {slot : Slot}
    (a : RootInput profile base scope initial) (r : Cursor base initial s (stageStart slot.stage))
    (target : canonical (address base) = true)
    (front : Replay scope initial prev (childEntry slot.stage s))
    (link : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
      base + BitVec.ofNat 64 (stageSite slot.stage + 5))
    (bound : ofLE (rightBytes slot s) < order) : Ready a.toEntryInput slot s := by
  let text := a.scalarText.transfer front a.sharedStable
  refine ⟨r.stack, r.modulus, r.pc, r.live, target, link, text, text.pool.2.1, ?_⟩
  rw [text.pool.1]
  apply block_bound (bs := rightBytes slot s) _ bound
  cases slot
  · change blockAt (childEntry Slot.challenge.stage s).mem (regionSlice (frame initial) 1464 32).base =
      localBlock s 288
    rw [r.stackSlice 288 32 (by decide)]
    exact r.dispatchBlock a.toEntryInput target 288 (by decide)
  · change blockAt (childEntry Slot.unscale.stage s).mem
      ((regionSlice (Crypto.Ed25519.ScalarReduce.X86_64.poolRegion (Reduction.address base)) 72 32).base) = montgomeryR2
    rw [Reduction.pool_layout]
    exact text.poolBytes.2

theorem completedStage {profile base scope initial s out} {slot : Slot}
    (a : EntryInput profile base scope initial) (r : Cursor base initial s (stageStart slot.stage))
    (c : Ready a slot s) (done : Completed c out) :
    Cursor base initial out (stageSite slot.stage + 5) ∧
      localBlock out slot.dest = rfcMontgomery (localBlock s slot.left) (rightBytes slot s) ∧
      ∀ p, ¬writes slot initial p → out.mem.read p = s.mem.read p := by
  have geom := regions slot base initial s c.parentStack c.modulusPtr c.pc c.live c.target
  have shape := dispatch_shape slot base s c.pc c.live c.target
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  have keep (p : Val) (outside : ¬writes slot initial p) : out.mem.read p = s.mem.read p := by
    have raw := done.frame p
    rw [Ready.cpu] at raw
    refine (raw ?_).trans (a.dispatchKeeps slot.stage r.stack r.pc r.live (loc.symm ▸ c.target) p ?_)
    · rintro (h | h)
      · exact outside (.inr (.inr (geom.2.2.2.2.2.2 ▸ h)))
      · exact outside (.inl (geom.1 ▸ h))
    · exact fun link => outside (.inr (.inl link))
  have fit : 1176 + slot.dest + 32 ≤ 1664 := by cases slot <;> decide
  have preserves (p : Val) (saved : (savedArea initial).Contains p) : out.mem.read p = s.mem.read p := by
    apply keep
    have dis (off n : Nat) (fit : off + n ≤ 1664) (h : (regionSlice (frame initial) off n).Contains p) : False :=
      regionSlices_disjoint _ off n 1664 48 a.frameValid fit (by change 1712 ≤ 1712; decide) p ⟨h, saved⟩
    rintro (h | h | h)
    · exact dis 1120 48 (by decide) h
    · exact dis 1168 8 (by decide) h
    · exact dis _ 32 fit h
  refine ⟨r.next done.pc done.result.live done.stack done.saved preserves, ?_, keep⟩
  have value : encoded (readLimbs out.mem (resultRegion c.call.cpu).base) = expected c.call.cpu :=
    done.result.result
  rw [Ready.cpu] at value
  unfold expected at value
  simp only [encoded, ← blockAt_words] at value
  have left :
      blockAt (childEntry slot.stage s).mem (leftRegion (childEntry slot.stage s)).base =
        localBlock s slot.left := by
    rw [show (leftRegion (childEntry slot.stage s)).base = _ from shape.2.2.2.1]
    exact r.dispatchBlock a (loc.symm ▸ c.target) _ (by cases slot <;> decide)
  have right :
      blockAt (childEntry slot.stage s).mem (rightRegion (childEntry slot.stage s)).base =
        rightBytes slot s := by
    rw [show (rightRegion (childEntry slot.stage s)).base = _ from shape.2.2.2.2.1]
    cases slot
    · exact r.dispatchBlock a c.target 288 (by decide)
    · rw [Slot.right, c.modulusPtr]
      exact c.text.poolBytes.2
  have table :
      blockAt (childEntry slot.stage s).mem (tableRegion (childEntry slot.stage s)).base =
        Crypto.Ed25519.ScalarAdd.orderBytes := by
    rw [geom.2.2.2.2.2.1, Reduction.pool_layout]
    exact c.text.poolBytes.1
  unfold localBlock
  rw [done.stack, ← show (resultRegion (childEntry slot.stage s)).base = _ from shape.2.2.2.2.2.2,
    value, table, left, right, generic_at_order]
  rfl

theorem pairedStage {profile base scope initial other s t}
    (a : RootInput profile base scope initial) (b : RootInput profile base scope other)
    (slot : Slot) {prev} (frontA : Replay scope initial prev s) (frontB : Replay scope other prev t)
    (l : Cursor base initial s (stageStart slot.stage)) (r : Cursor base other t (stageStart slot.stage))
    (sameStack : initial.regs.get .rsp = other.regs.get .rsp)
    (boundA : ofLE (rightBytes slot s) < order) (boundB : ofLE (rightBytes slot t) < order) :
    ∃ u v events, Replay scope s events u ∧ Replay scope t events v ∧
      events.length ≤ 300 ∧
      Cursor base initial u (stageSite slot.stage + 5) ∧ Cursor base other v (stageSite slot.stage + 5) ∧
      localBlock u slot.dest = rfcMontgomery (localBlock s slot.left) (rightBytes slot s) ∧
      localBlock v slot.dest = rfcMontgomery (localBlock t slot.left) (rightBytes slot t) ∧
      (∀ p, ¬writes slot initial p → u.mem.read p = s.mem.read p) ∧
      (∀ p, ¬writes slot other p → v.mem.read p = t.mem.read p) := by
  have target := baseTarget a
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  obtain ⟨dispatchA, returnA⟩ := a.toEntryInput.runDispatch slot.stage frontA l.stack l.pc l.live (loc.symm ▸ target)
  obtain ⟨dispatchB, returnB⟩ := b.toEntryInput.runDispatch slot.stage frontB r.stack r.pc r.live (loc.symm ▸ target)
  let ca := stageReady a l target (frontA.append dispatchA) returnA boundA
  let cb := stageReady b r target (frontB.append dispatchB) returnB boundB
  have sp := l.sameStack r sameStack
  obtain ⟨u, v, events, execA, execB, work, outA, outB⟩ := pairedChild ca cb sp
  have sameDispatch : dispatchTrace slot.stage base (s.regs.get .rsp) =
      dispatchTrace slot.stage base (t.regs.get .rsp) := by rw [sp]
  have cost : (dispatchTrace slot.stage base (s.regs.get .rsp)).length ≤ 5 := by
    rw [dispatch_length]; cases slot <;> decide +kernel
  have count : events.length ≤ 295 := by rw [work]; decide +kernel
  obtain ⟨cursorA, valueA, keepA⟩ := completedStage _ l ca outA
  obtain ⟨cursorB, valueB, keepB⟩ := completedStage _ r cb outB
  have enterA : Replay scope s (dispatchTrace slot.stage base (s.regs.get .rsp)) ca.call.cpu := by
    rw [Ready.cpu]; exact dispatchA
  have enterB : Replay scope t (dispatchTrace slot.stage base (s.regs.get .rsp)) cb.call.cpu := by
    rw [Ready.cpu, sameDispatch]; exact dispatchB
  exact ⟨u, v, _, enterA.append execA, enterB.append execB,
    by simp only [List.length_append]; omega, cursorA, cursorB, valueA, valueB, keepA, keepB⟩

#print axioms pairedStage

end Crypto.Ed25519.Sign.X86_64.Product
