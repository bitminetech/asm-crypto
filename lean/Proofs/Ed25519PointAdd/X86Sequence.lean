import Proofs.Ed25519PointAdd.X86FieldReplay

namespace Crypto.Ed25519.PointAdd.X86_64
open X86 Crypto.Baseline
open Crypto.X25519.Add (fieldRegion)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)
open Crypto.Ed25519.PublicKey.X86_64 (snapshotWords_frame)
open Crypto.SHA512Block.X86_64 (blockObservation)

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def boundaryOffset (n : Nat) : Nat := ((instructions.take (72 + 4 * n)).map Array.size).sum

theorem boundaryNext (i : Cursor) : boundaryOffset (i.val + 1) = callSite i + 5 := by
  fin_cases i <;> decide +kernel

theorem NativePath.keepsShared {base : Val} {c : Invocation base} {s out : Cpu} {events : List Event}
    (run : NativePath base c.auth s events out) (grants : ScopedAuthority (borrow base c.cpu) c.auth)
    (p : Val) (sharedByte : shared base c.cpu p) : out.mem.read p = s.mem.read p :=
  run.keeps p (fun e belongs writes =>
    disjointFromShared c p ((run.accesses grants e belongs).2.1 p writes) sharedByte)

theorem NativePath.keepsWrapper {base : Val} {c : Invocation base} {s out : Cpu} {events : List Event}
    (run : NativePath base c.auth s events out) (grants : ScopedAuthority (borrow base c.cpu) c.auth)
    (code : loaded instructions base s) : loaded instructions base out := by
  intro j fits
  have here : (wrapperRegion base).Contains (base + BitVec.ofNat 64 j) := caller_region_contains_offset _ c.wrapperFits j fits
  change UInt8.ofBitVec (out.mem.read _) = _
  rw [run.keepsShared grants _ (.inl here)]
  exact code j fits

theorem NativePath.keepsChild {base : Val} {c : Invocation base} {s out : Cpu} {events : List Event}
    (run : NativePath base c.auth s events out) (grants : ScopedAuthority (borrow base c.cpu) c.auth)
    (op : Operation) (code : loaded (childBytes op) (childBase base op) s) :
    loaded (childBytes op) (childBase base op) out := by
  intro j fits
  have here : (childRegion base op).Contains (childBase base op + BitVec.ofNat 64 j) := caller_region_contains_offset _ (c.childFits op) j fits
  change UInt8.ofBitVec (out.mem.read _) = _
  rw [run.keepsShared grants _ (.inr (.inl ⟨op, here⟩))]
  exact code j fits

theorem capturePath {base : Val} (c : Invocation base)
    (grants : ScopedAuthority (borrow base c.cpu) c.auth) :
    ∃ events, NativePath base c.auth c.cpu events (captured c.cpu) ∧ events.length = 72 ∧
      AtIndex c (boundaryOffset 0) (captured c.cpu) ∧
      events = blockObservation saveCode c.cpu ++ blockObservation pointerCode (saved c.cpu) := by
  obtain ⟨first, before, countA, seenA⟩ := NativePath.ofSeedAccess (saved_placement c)
  obtain ⟨last, after, countB, seenB⟩ := NativePath.ofSeedAccess (snapshotPlacement c)
  have all : NativePath base c.auth c.cpu (first ++ last) (captured c.cpu) := before.append after
  have r := capturedRegs c
  refine ⟨_, all, ?_, ⟨r.1, r.2.1, r.2.2.1, all.keepsWrapper grants c.code,
    fun op => all.keepsChild grants op (c.child op), r.2.2.2⟩, by rw [seenA, seenB]⟩
  rw [List.length_append, countA, countB]
  rfl

def saveArea (s : Cpu) : Region := slice (stackRegion s) 664 48

theorem saveValid {base : Val} (c : Invocation base) : (saveArea c.cpu).Valid :=
  slice_valid c.stackValid (by decide : 664 + 48 ≤ 712) (by decide)

theorem saveBase (s : Cpu) : (saveArea s).base = s.regs.get .rsp - 48#64 := by
  change s.regs.get .rsp - 712#64 + 664#64 = _
  bv_omega

theorem snapshotKeepsSave {base : Val} (c : Invocation base) (p : Val) (held : (saveArea c.cpu).Contains p) :
    (captured c.cpu).mem.read p = (saved c.cpu).mem.read p := by
  have a := pointersLayout c
  have b := (leftGrant c).2
  have gap (right : Bool) : ¬(slice (stackRegion c.cpu) (80 + copyOffset right) 128).Contains p := by
    intro hit
    cases right
    · exact disjointSlices c.stackValid (by decide : 80+128 ≤ 712) (by decide : 664+48 ≤ 712)
        (by decide) (by decide) (by decide) p ⟨hit, held⟩
    · exact disjointSlices c.stackValid (by decide : 208+128 ≤ 712) (by decide : 664+48 ≤ 712)
        (by decide) (by decide) (by decide) p ⟨hit, held⟩
  exact (copyMemoryFrame c true _ b.running (b.stack.trans a.2.2.1) p (gap true)).trans
    ((copyMemoryFrame c false _ a.2.1 a.2.2.1 p (gap false)).trans
      (congrArg (fun mem : X86.Mem => mem.read p) a.2.2.2.2.1))

theorem ChildTrace.keepsSave {base : Val} {c : Invocation base} {s out : Cpu} {i : Cursor}
    (trace : ChildTrace c s out i) (h : StageBoundary c s i) (p : Val)
    (held : (saveArea c.cpu).Contains p) : out.mem.read p = s.mem.read p := by
  refine trace.outside p ?_ ?_ ?_
  · rcases shape : (stage i).dst with off | off | _
    · have good : (Slot.local off).Valid := shape ▸ (stage_slots i).2.2.1
      have fit : off + 32 ≤ 576 := good.2
      rw [h.localAddress]
      exact fun here => disjointSlices c.stackValid (by omega : 80 + off + 32 ≤ 712)
        (by decide : 664 + 48 ≤ 712) (by decide) (by decide) (by omega) p ⟨here, held⟩
    · have good : (Slot.output off).Valid := shape ▸ (stage_slots i).2.2.1
      change ¬(fieldRegion (s.regs.get .rbx + BitVec.ofNat 64 off)).Contains p
      rw [h.out]
      exact fun here => c.stackOutput p ⟨slice_inside c.stackValid (by decide : 664 + 48 ≤ 712) (by decide) p held,
        slice_inside c.outputFits good.2 (by decide) p here⟩
    · exact (destination_private i shape).elim
  · rw [h.scratchGeometry]
    exact fun here => disjointSlices c.stackValid (by decide : 0 + 72 ≤ 712)
      (by decide : 664 + 48 ≤ 712) (by decide) (by decide) (by decide) p ⟨here, held⟩
  · rw [h.linkGeometry]
    exact fun here => disjointSlices c.stackValid (by decide : 72 + 8 ≤ 712)
      (by decide : 664 + 48 ≤ 712) (by decide) (by decide) (by decide) p ⟨here, held⟩

theorem nextStage {base : Val} {c : Invocation base} {s : Cpu} (i : Cursor)
    (h : StageBoundary c s i) (grants : ScopedAuthority (borrow base c.cpu) c.auth) :
    ∃ out, ∃ child : ChildTrace c s out i, AtIndex c (boundaryOffset (i.val + 1)) out ∧
      ∃ setup, NativePath base c.auth s (setup ++ child.events) out ∧ setup.length = 4 ∧
      setup = blockObservation (argumentCode i) s ++
        [((run (argumentCode i) s).rip, Crypto.SHA512Block.X86_64.seedCall (displacement i),
          Crypto.SHA512Block.X86_64.seedCallAccess (run (argumentCode i) s))] := by
  have existsChild : ∃ out, Nonempty (ChildTrace c s out i) := by
    cases op : (stage i).operation
    · exact serialMul h op
    · exact serialAdd h op
    · exact serialSub h op
  obtain ⟨out, ⟨child⟩⟩ := existsChild
  obtain ⟨setup, dispatch, count, trace⟩ := h.dispatchPath
  have full := dispatch.append child.path
  exact ⟨out, child, ⟨by rw [boundaryNext]; exact child.pc, child.stack.trans h.stack,
    child.destination.trans h.out, full.keepsWrapper grants h.text,
    fun op => full.keepsChild grants op (h.child op), child.live⟩,
    setup, full, count, trace⟩

end Crypto.Ed25519.PointAdd.X86_64
