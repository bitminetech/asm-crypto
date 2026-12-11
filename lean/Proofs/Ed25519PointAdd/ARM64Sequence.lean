import Proofs.Ed25519PointAdd.ARM64CaptureWords
import Proofs.Ed25519PointAdd.ARM64FieldReplay

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PointDouble.ARM64 (keepsRead mapRun)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canRead writeWords_canWrite)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)
open Crypto.X25519.Add (fieldRegion)

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

def saveArea (s : State) : Region := slice (stackRegion s) 640 96

theorem saveValid {base : Word} (c : Invocation base) : (saveArea c.cpu).Valid :=
  slice_valid c.stackValid (by decide : 640 + 96 ≤ 736) (by decide)

theorem saveStack {base : Word} (c : Invocation base) (p : Word) (h : (saveArea c.cpu).Contains p) :
    (stackRegion c.cpu).Contains p :=
  slice_inside c.stackValid (by decide : 640 + 96 ≤ 736) (by decide) p h

structure AtIndex {base : Word} (c : Invocation base) (n : Nat) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (232 + 16 * n)
  stack : s.sp = floor c.cpu
  out : s.readReg64 .x19 = (outputRegion c.cpu).base
  text : (program base).CodeLoaded s.mem
  child : ∀ op, (childImage base op).CodeLoaded s.mem
  live : s.status = .Running
  stackRead : ∀ p, (stackRegion c.cpu).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion c.cpu).Contains p → s.mem.canWrite p 1 = true
  coefficientRead : ∀ p, (coefficientRegion base).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputRegion c.cpu).Contains p → s.mem.canWrite p 1 = true
  saved : SameCellsOn (saveArea c.cpu).Contains s.mem (frameMem c.cpu 96#64)

theorem AtIndex.boundary {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (entry : AtIndex c i.val s) : StageBoundary c s i :=
  ⟨entry.pc, entry.stack, entry.out, entry.text, entry.child, entry.live, entry.stackRead,
    entry.stackWrite, entry.coefficientRead, entry.outputWrite⟩

private theorem capturedSaved {base : Word} (c : Invocation base) :
    SameCellsOn (saveArea c.cpu).Contains (captured c.cpu).mem (frameMem c.cpu 96#64) := by
  intro p inside
  have split : (slice (stackRegion c.cpu) 64 256).Disjoint (saveArea c.cpu) :=
    disjointSlices c.stackValid (by decide : 64 + 256 ≤ 736) (by decide : 640 + 96 ≤ 736)
      (by decide) (by decide) (by decide)
  unfold captured
  rw [snapshot_memory c 8 (by decide)]
  exact writeWords_outside _ _ _ _ _ (by
    rw [stackFloor]
    exact caller_outside_delta _ (slice_valid c.stackValid (by decide : 64 + 256 ≤ 736) (by decide))
      p (fun copy => split p ⟨copy, inside⟩))

theorem captureBoundary {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (image base) c.cpu events (captured c.cpu) ∧ events.length = 58 ∧
      AtIndex c 0 (captured c.cpu) ∧
      events = Crypto.HMACSHA256.ARM64.decodedEvents entryCode c.cpu := by
  obtain ⟨events, path, count, obs⟩ := capture_path c
  have full := mapRun (after := image base) (fun _ : Unit => (none : Option Operation)) (fun _ => rfl) path
  have r := captured_regs c
  have writes p (h : c.cpu.mem.canWrite p 1 = true) : (captured c.cpu).mem.canWrite p 1 = true := by
    unfold Arm64.Memory.canWrite at *
    simp only [allPerm_true_iff] at *
    exact fun j hj => (full.keeps_permissions (p + BitVec.ofNat 64 j)) ▸ h j hj
  exact ⟨events, full, count, ⟨r.1, r.2.1, r.2.2.1, full.keeps_code c.text,
    fun op => full.keeps_code (c.child op), r.2.2.2,
    fun p h => keepsRead full p 1 (c.stackRead p h), fun p h => writes p (c.stackWrite p h),
    fun p h => keepsRead full p 1 (c.coefficientRead p h),
    fun p h => writes p (c.outputWrite p h), capturedSaved c⟩, obs⟩

theorem ChildTrace.saves {base : Word} {c : Invocation base} {s out : State} {i : Cursor}
    (trace : ChildTrace c s out i) (h : StageBoundary c s i)
    (saved : SameCellsOn (saveArea c.cpu).Contains s.mem (frameMem c.cpu 96#64)) :
    SameCellsOn (saveArea c.cpu).Contains out.mem (frameMem c.cpu 96#64) := by
  intro p inside
  refine (trace.outside p ?_ ?_).trans (saved p inside)
  · intro dst
    rcases shape : (stage i).dst with off | off | _
    · have valid : (Slot.local off).Valid := shape ▸ (stage_slots i).2.2.1
      have fit : off + 32 ≤ 576 := valid.2
      rw [shape, h.localAddress] at dst
      exact disjointSlices c.stackValid (by omega : 64 + off + 32 ≤ 736)
        (by decide : 640 + 96 ≤ 736) (by decide) (by decide) (by omega) p ⟨dst, inside⟩
    · have valid : (Slot.output off).Valid := shape ▸ (stage_slots i).2.2.1
      rw [shape] at dst
      change (fieldRegion (s.readReg64 .x19 + BitVec.ofNat 64 off)).Contains p at dst
      rw [h.out] at dst
      exact c.stackOutput p ⟨saveStack c p inside, slice_inside c.outputFits valid.2 (by decide) p dst⟩
    · exact destination_private i shape
  · intro scratch
    rw [h.scratchAddress] at scratch
    have starts : slice (stackRegion c.cpu) 0 64 = (⟨(stackRegion c.cpu).base, 64⟩ : Region) := by simp [slice]
    exact disjointSlices c.stackValid (by decide : 0 + 64 ≤ 736)
      (by decide : 640 + 96 ≤ 736) (by decide) (by decide) (by decide) p ⟨starts ▸ scratch, inside⟩

theorem nextStage {base : Word} {c : Invocation base} {s : State} (i : Cursor) (entry : AtIndex c i.val s) :
    ∃ out, ∃ trace : ChildTrace c s out i, AtIndex c (i.val + 1) out ∧
      ∃ dispatchEvents, LinkedExecution (image base) s (dispatchEvents ++ trace.events) out ∧ dispatchEvents.length = 4 ∧
        dispatchEvents = Crypto.AES128CTR.ARM64.preparedCallEvents (argumentCode i) (displacement i) s := by
  let h := entry.boundary
  have serial : ∃ out, Nonempty (ChildTrace c s out i) := by
    cases hop : (stage i).operation
    · exact serialMul h hop
    · exact serialAdd h hop
    · exact serialSub h hop
  obtain ⟨out, ⟨trace⟩⟩ := serial
  obtain ⟨setup, dispatch, count, obs⟩ := dispatch i h.pc h.text h.live
  have full := (mapRun (after := image base) (fun _ : Unit => (none : Option Operation))
    (fun _ => rfl) dispatch).append trace.path
  have writes p (grant : s.mem.canWrite p 1 = true) : out.mem.canWrite p 1 = true := by
    unfold Arm64.Memory.canWrite at *
    simp only [allPerm_true_iff] at *
    exact fun j hj => (full.keeps_permissions (p + BitVec.ofNat 64 j)) ▸ grant j hj
  refine ⟨out, trace, ⟨?_, trace.stack.trans entry.stack, trace.destination.trans entry.out,
    full.keeps_code entry.text, fun op => full.keeps_code (entry.child op), trace.live,
    fun p hp => keepsRead full p 1 (entry.stackRead p hp), fun p hp => writes p (entry.stackWrite p hp),
    fun p hp => keepsRead full p 1 (entry.coefficientRead p hp),
    fun p hp => writes p (entry.outputWrite p hp), trace.saves h entry.saved⟩, setup, full, count, obs⟩
  rw [trace.pc, callStart, Nat.mul_succ, Nat.add_assoc]

end Crypto.Ed25519.PointAdd.ARM64
