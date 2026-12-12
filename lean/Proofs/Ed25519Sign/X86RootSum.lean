import Proofs.Ed25519Sign.X86RootScalarValues

namespace Crypto.Ed25519.Sign.X86_64.Sum

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.Ed25519.ScalarReduce.X86_64 (blockAt blockAt_words)
open Crypto.Ed25519.ScalarAdd (order orderBytes rfcAdd generic_at_order)
open Crypto.Ed25519.ScalarAdd.X86_64.Standard (expected encodeLimbs)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE)

theorem readLimbs_agrees (m : Mem) (p : Val) :
    Crypto.Ed25519.ScalarAdd.X86_64.readLimbs m p = readLimbs m p := by
  simp only [Crypto.Ed25519.ScalarAdd.X86_64.readLimbs, readLimbs, ← Crypto.X86_64.byteView_read64]

theorem standardLimbs_agrees (m : Mem) (p : Val) :
    Crypto.P256.ModAdd.X86_64.readLimbs m p = readLimbs m p :=
  readLimbs_agrees m p

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def writes (initial : Cpu) (p : Val) : Prop :=
  (regionSlice (frame initial) 1168 8).Contains p ∨
  (regionSlice (signatureRegion initial) 32 32).Contains p

theorem baseTarget {profile base scope initial} (a : RootInput profile base scope initial) :
    canonical (address base) = true := by
  have t := a.scalarText.code .addition
  rw [code_place base] at t
  exact destination_target a.toEntryInput t (by decide +kernel)

def stageReady {profile base scope initial s prev}
    (a : RootInput profile base scope initial) (r : Cursor base initial s 281)
    (target : canonical (address base) = true)
    (front : Replay scope initial prev (childEntry .scalarAdd s))
    (link : (childEntry .scalarAdd s).mem.readSize .q ((childEntry .scalarAdd s).regs.get .rsp) = base + 309#64)
    (left : ofLE (localBlock s 256) < order) (right : ofLE (localBlock s 128) < order) :
    Ready a.toEntryInput s := by
  let text := a.scalarText.transfer front a.sharedStable
  refine ⟨r.stack, r.modulus, r.signature, r.pc, r.live, target, link, text, a.signature, ?_, ?_⟩
  · rw [standardLimbs_agrees, standardLimbs_agrees, text.pool.1]
    exact block_bound (r.dispatchBlock a.toEntryInput target 256 (by decide)) left
  · rw [standardLimbs_agrees, standardLimbs_agrees, text.pool.1]
    exact block_bound (r.dispatchBlock a.toEntryInput target 128 (by decide)) right

theorem completedStage {profile base scope initial s out}
    (a : EntryInput profile base scope initial) (r : Cursor base initial s 281)
    (c : Ready a s) (done : Completed c out) :
    Cursor base initial out 309 ∧
      blockAt out.mem (initial.regs.get .rdx + 32#64) = rfcAdd (localBlock s 256) (localBlock s 128) ∧
      ∀ p, ¬writes initial p → out.mem.read p = s.mem.read p := by
  have geom := regions base initial s c.parentStack c.modulusPtr c.signaturePtr c.pc c.live c.target
  have shape := dispatch_shape base s c.pc c.live c.target
  have keep (p : Val) (outside : ¬writes initial p) : out.mem.read p = s.mem.read p := by
    have raw := done.frame p
    rw [Ready.cpu] at raw
    refine (raw (fun h => outside (.inr (geom.2.2.2.2 ▸ h)))).trans
      (a.dispatchKeeps .scalarAdd r.stack r.pc r.live c.target p (fun link => outside (.inl link)))
  have preserves (p : Val) (saved : (savedArea initial).Contains p) : out.mem.read p = s.mem.read p := by
    apply keep
    rintro (h | h)
    · exact regionSlices_disjoint _ 1168 8 1664 48 a.frameValid (by decide) (by change 1712 ≤ 1712; decide) p ⟨h, saved⟩
    · exact c.signature.apart p ⟨regionSlice_inside _ 32 32 c.signature.extent (by change 64 ≤ 64; decide) p h,
        a.framePart 1664 48 (by decide) p saved⟩
  refine ⟨r.next done.pc done.result.live done.stack done.saved preserves, ?_, keep⟩
  have value := done.result.outputBytes
  rw [Ready.cpu] at value
  unfold expected at value
  simp only [encodeLimbs, readLimbs_agrees, ← blockAt_words, shape.2.2.2.1, shape.2.2.2.2.1,
    shape.2.2.2.2.2.1, shape.2.2.2.2.2.2, c.modulusPtr, c.signaturePtr] at value
  rw [value, r.dispatchBlock a c.target 256 (by decide), r.dispatchBlock a c.target 128 (by decide),
    c.text.poolBytes.1, generic_at_order]

theorem pairedStage {profile base scope initial other s t}
    (a : RootInput profile base scope initial) (b : RootInput profile base scope other)
    {prev} (frontA : Replay scope initial prev s) (frontB : Replay scope other prev t)
    (l : Cursor base initial s 281) (r : Cursor base other t 281)
    (sameStack : initial.regs.get .rsp = other.regs.get .rsp)
    (sameSig : initial.regs.get .rdx = other.regs.get .rdx)
    (leftA : ofLE (localBlock s 256) < order) (rightA : ofLE (localBlock s 128) < order)
    (leftB : ofLE (localBlock t 256) < order) (rightB : ofLE (localBlock t 128) < order) :
    ∃ u v events, Replay scope s events u ∧ Replay scope t events v ∧
      events.length ≤ 34 ∧
      Cursor base initial u 309 ∧ Cursor base other v 309 ∧
      blockAt u.mem (initial.regs.get .rdx + 32#64) = rfcAdd (localBlock s 256) (localBlock s 128) ∧
      blockAt v.mem (other.regs.get .rdx + 32#64) = rfcAdd (localBlock t 256) (localBlock t 128) ∧
      (∀ p, ¬writes initial p → u.mem.read p = s.mem.read p) ∧
      (∀ p, ¬writes other p → v.mem.read p = t.mem.read p) := by
  have target := baseTarget a
  obtain ⟨dispatchA, returnA⟩ := a.toEntryInput.runDispatch .scalarAdd frontA l.stack l.pc l.live target
  obtain ⟨dispatchB, returnB⟩ := b.toEntryInput.runDispatch .scalarAdd frontB r.stack r.pc r.live target
  let ca := stageReady a l target (frontA.append dispatchA) returnA leftA rightA
  let cb := stageReady b r target (frontB.append dispatchB) returnB leftB rightB
  have sp := l.sameStack r sameStack
  obtain ⟨u, v, events, execA, execB, work, outA, outB⟩ := pairedChild ca cb sp sameSig
  have sameDispatch : dispatchTrace .scalarAdd base (s.regs.get .rsp) =
      dispatchTrace .scalarAdd base (t.regs.get .rsp) := by rw [sp]
  have cost : (dispatchTrace .scalarAdd base (s.regs.get .rsp)).length = 5 := by rw [dispatch_length]; decide +kernel
  obtain ⟨cursorA, valueA, keepA⟩ := completedStage _ l ca outA
  obtain ⟨cursorB, valueB, keepB⟩ := completedStage _ r cb outB
  have enterA : Replay scope s (dispatchTrace .scalarAdd base (s.regs.get .rsp)) ca.call.cpu := by
    rw [Ready.cpu]; exact dispatchA
  have enterB : Replay scope t (dispatchTrace .scalarAdd base (s.regs.get .rsp)) cb.call.cpu := by
    rw [Ready.cpu, sameDispatch]; exact dispatchB
  exact ⟨u, v, _, enterA.append execA, enterB.append execB,
    by simp only [List.length_append]; omega, cursorA, cursorB, valueA, valueB, keepA, keepB⟩

#print axioms pairedStage

end Crypto.Ed25519.Sign.X86_64.Sum
