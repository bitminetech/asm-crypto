import Proofs.Ed25519PointDouble.X86FieldReplay

namespace Crypto.Ed25519.PointDouble.X86_64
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

def boundaryOffset (n : Nat) : Nat := ((instructions.take (40 + 4 * n)).map Array.size).sum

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
    ∃ events, NativePath base c.auth c.cpu events (captured c.cpu) ∧ events.length = 40 ∧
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

def saveArea (s : Cpu) : Region := slice (stackRegion s) 472 48

theorem saveValid {base : Val} (c : Invocation base) : (saveArea c.cpu).Valid :=
  slice_valid c.stackValid (by decide : 472 + 48 ≤ 520) (by decide)

theorem saveBase (s : Cpu) : (saveArea s).base = s.regs.get .rsp - 48#64 := by
  change s.regs.get .rsp - 520#64 + 472#64 = _
  bv_omega

theorem snapshotKeepsSave {base : Val} (c : Invocation base) (p : Val) (held : (saveArea c.cpu).Contains p) :
    (captured c.cpu).mem.read p = (saved c.cpu).mem.read p := by
  have outside (j : Nat) (hj : j < 16) :
      8 ≤ (p - ((pointersSet c.cpu).regs.get .rsp + BitVec.ofNat 64 (0 + 8 * j))).toNat := by
    rw [(pointersLayout c).2.2.1, ← snapshotAreaBase, Nat.zero_add]
    let region := slice (stackRegion c.cpu) (80 + 8 * j) 8
    have nav : (slice (stackRegion c.cpu) 80 128).base + BitVec.ofNat 64 (8 * j) = region.base := by
      simp [region, slice, BitVec.ofNat_add, BitVec.add_assoc]
    rw [nav]
    have fit : 80 + 8 * j + 8 ≤ 520 := by omega
    apply caller_outside_delta _ (slice_valid c.stackValid fit (by decide))
    intro wrote
    exact disjointSlices c.stackValid fit (by decide : 472 + 48 ≤ 520)
      (by decide) (by decide) (by omega) p ⟨wrote, held⟩
  have same := snapshotWords_frame (pointersSet c.cpu) .rdi 0 16 (pointersLayout c).2.1 p outside
  rw [← (pointersLayout c).2.2.2.2.2]
  exact congrArg (fun c => (c.map Prod.snd).getD 0#8) same

theorem ChildTrace.keepsSave {base : Val} {c : Invocation base} {s out : Cpu} {i : Cursor}
    (trace : ChildTrace c s out i) (h : StageBoundary c s i) (p : Val)
    (held : (saveArea c.cpu).Contains p) : out.mem.read p = s.mem.read p := by
  refine trace.outside p ?_ ?_ ?_
  · rcases shape : (stage i).dst with off | off
    · have good : (Slot.local off).Valid := shape ▸ (stage_slots i).2.2.1
      have fit : off + 32 ≤ 384 := good.2
      rw [h.localAddress]
      exact fun here => disjointSlices c.stackValid (by omega : 80 + off + 32 ≤ 520)
        (by decide : 472 + 48 ≤ 520) (by decide) (by decide) (by omega) p ⟨here, held⟩
    · have good : (Slot.output off).Valid := shape ▸ (stage_slots i).2.2.1
      change ¬(fieldRegion (s.regs.get .rbx + BitVec.ofNat 64 off)).Contains p
      rw [h.out]
      exact fun here => c.stackOutput p ⟨slice_inside c.stackValid (by decide : 472 + 48 ≤ 520) (by decide) p held,
        slice_inside c.outputFits good.2 (by decide) p here⟩
  · rw [h.scratchGeometry]
    exact fun here => disjointSlices c.stackValid (by decide : 0 + 72 ≤ 520)
      (by decide : 472 + 48 ≤ 520) (by decide) (by decide) (by decide) p ⟨here, held⟩
  · rw [h.linkGeometry]
    exact fun here => disjointSlices c.stackValid (by decide : 72 + 8 ≤ 520)
      (by decide : 472 + 48 ≤ 520) (by decide) (by decide) (by decide) p ⟨here, held⟩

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

end Crypto.Ed25519.PointDouble.X86_64
