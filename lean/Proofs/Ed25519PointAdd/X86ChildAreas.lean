import Proofs.Ed25519PointAdd.X86SlotAreas
import Proofs.Ed25519PointAdd.X86NativePath

namespace Crypto.Ed25519.PointAdd.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority store64_outside)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)
open Crypto.X25519.Add (fieldRegion)
open Crypto.X86_64 (Event ReportedAccess)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem disjointFromShared {base : Val} (c : Invocation base) (p : Val)
    (inside : (borrow base c.cpu).exclusive p) : ¬shared base c.cpu p := by
  rcases inside with h | h
  · exact c.stackShared p h
  · exact c.outputShared p h

theorem leftSlot (i : Cursor) : ∃ off, (stage i).left = .local off := by fin_cases i <;> exact ⟨_, rfl⟩
theorem rightSlot (i : Cursor) : (stage i).right = .coefficient ∨ ∃ off, (stage i).right = .local off := by
  fin_cases i <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

theorem StageBoundary.readSlot {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) (readSlot : slot = .coefficient ∨ ∃ off, slot = .local off)
    (p : Val) (inside : (fieldRegion (slotAddress base s slot)).Contains p) :
    canonical p = true ∧ c.auth.readable p := by
  rcases readSlot with rfl | ⟨off, rfl⟩
  · rw [coefficientAddress] at inside
    exact ⟨c.addresses p (.inl (.inr (.inr (.inr (.inr (.inr inside)))))), c.coefficientRead p inside⟩
  · refine ⟨c.addresses p (.inr (h.slotInside valid (by intro eq; cases eq) p inside)), ?_⟩
    exact h.localReadable valid p inside

def nestedLink (s : Cpu) : Region := ⟨s.regs.get .rsp - 8#64, 8⟩
def nestedScratch (s : Cpu) : Region := ⟨s.regs.get .rsp - 80#64, 72⟩

theorem StageBoundary.linkGeometry {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) : nestedLink s = slice (stackRegion c.cpu) 72 8 := by
  unfold nestedLink slice
  congr 1
  rw [h.stack]
  change c.cpu.regs.get .rsp - 632#64 - 8#64 = c.cpu.regs.get .rsp - 712#64 + 72#64
  bv_omega

theorem StageBoundary.scratchGeometry {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) : nestedScratch s = slice (stackRegion c.cpu) 0 72 := by
  unfold nestedScratch slice
  rw [h.scratchAddress]
  simp

theorem StageBoundary.linkValid {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) : (nestedLink s).Valid := by
  rw [h.linkGeometry]
  exact slice_valid c.stackValid (by decide : 72 + 8 ≤ 712) (by decide)

theorem StageBoundary.scratchValid {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) : (nestedScratch s).Valid := by
  rw [h.scratchGeometry]
  exact slice_valid c.stackValid (by decide : 0 + 72 ≤ 712) (by decide)

theorem StageBoundary.linkInside {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) (p : Val) (hp : (nestedLink s).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [h.linkGeometry] at hp
  exact slice_inside c.stackValid (by decide : 72 + 8 ≤ 712) (by decide) p hp

theorem StageBoundary.scratchInside {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) (p : Val) (hp : (nestedScratch s).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [h.scratchGeometry] at hp
  exact slice_inside c.stackValid (by decide : 0 + 72 ≤ 712) (by decide) p hp

theorem StageBoundary.linkSlot {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) :
    (nestedLink s).Disjoint (fieldRegion (slotAddress base s slot)) := by
  intro p both
  apply h.scratchDisjoint valid p ⟨?_, both.2⟩
  have g := h.linkGeometry
  have localArea : (⟨(stackRegion c.cpu).base, 80⟩ : Region) = slice (stackRegion c.cpu) 0 80 := by simp [slice]
  rw [h.scratchAddress, localArea]
  have span : (slice (stackRegion c.cpu) 0 80).Valid := slice_valid c.stackValid (by decide : 0 + 80 ≤ 712) (by decide)
  have sub : nestedLink s = slice (slice (stackRegion c.cpu) 0 80) 72 8 := by rw [g]; simp [slice]
  exact slice_inside span (by decide : 72 + 8 ≤ 80) (by decide) p (sub ▸ both.1)

theorem StageBoundary.scratchSlot {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) {slot : Slot} (valid : slot.Valid) :
    (nestedScratch s).Disjoint (fieldRegion (slotAddress base s slot)) := by
  intro p both
  apply h.scratchDisjoint valid p ⟨?_, both.2⟩
  rw [h.scratchAddress]
  have full : (⟨(stackRegion c.cpu).base, 80⟩ : Region) = slice (stackRegion c.cpu) 0 80 := by simp [slice]
  rw [full]
  have span : (slice (stackRegion c.cpu) 0 80).Valid := slice_valid c.stackValid (by decide : 0 + 80 ≤ 712) (by decide)
  have sub : nestedScratch s = slice (slice (stackRegion c.cpu) 0 80) 0 72 := by rw [h.scratchGeometry]; simp [slice]
  exact slice_inside span (by decide : 0 + 72 ≤ 80) (by decide) p (sub ▸ both.1)

theorem StageBoundary.linkAlign {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) : (nestedLink s).base.toNat % 16 = 8 := by
  have fits : 640#64 ≤ c.cpu.regs.get .rsp := by
    have := c.stackFits
    change 640 ≤ (c.cpu.regs.get .rsp).toNat
    omega
  change (s.regs.get .rsp - 8#64).toNat % 16 = 8
  rw [h.stack, BitVec.sub_sub, show 632#64 + 8#64 = 640#64 by decide, BitVec.toNat_sub_of_le fits]
  have fit := c.stackFits
  have aligned := c.stackAligned
  change ((c.cpu.regs.get .rsp).toNat - 640) % 16 = 8
  omega

theorem StageBoundary.callEffect {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) : CallState i base s (called i s) :=
  calledEffect i c h.pc h.text h.live h.stack

theorem StageBoundary.callKeeps {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) (p : Val) (outside : ¬(nestedLink s).Contains p) :
    (called i s).mem.read p = s.mem.read p := by
  rw [h.callEffect.memory]
  exact store64_outside _ _ _ _ (caller_outside_delta _ h.linkValid p outside)

theorem StageBoundary.callCode {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) (op : Operation) : loaded (childBytes op) (childBase base op) (called i s) := by
  intro j fit
  have hit : (childRegion base op).Contains (childBase base op + BitVec.ofNat 64 j) :=
    caller_region_contains_offset _ (c.childFits op) j (by simpa only [childRegion] using fit)
  have away : ¬(nestedLink s).Contains (childBase base op + BitVec.ofNat 64 j) :=
    fun atLink => c.stackShared _ (h.linkInside _ atLink) (.inr (.inl ⟨op, hit⟩))
  change UInt8.ofBitVec ((called i s).mem.read _) = _
  rw [h.callKeeps _ away]
  exact h.child op j fit

theorem StageBoundary.returnCanonical {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) : canonical ((called i s).mem.readSize .q ((called i s).regs.get .rsp)) = true := by
  rw [h.callEffect.returnWord]
  exact (c.wrapperCode.code _ (returnOffset i)).1

theorem StageBoundary.dispatchPath {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) :
    ∃ events, NativePath base c.auth s events (called i s) ∧ events.length = 4 ∧
      events = Crypto.SHA512Block.X86_64.blockObservation (argumentCode i) s ++
        [((run (argumentCode i) s).rip, Crypto.SHA512Block.X86_64.seedCall (displacement i),
          Crypto.SHA512Block.X86_64.seedCallAccess (run (argumentCode i) s))] := by
  obtain ⟨argEvents, path, count, trace⟩ :=
    NativePath.ofSeedAccess (argumentPlacement i h.pc h.text c.wrapperCode h.live)
  have direct := NativePath.ofDirect (arguments i s h.pc h.live).live (directPath i c h.pc h.text h.live h.stack)
  refine ⟨_, path.append direct, ?_, by rw [trace]⟩
  rw [List.length_append, count, List.length_singleton]
  fin_cases i <;> decide +kernel

end Crypto.Ed25519.PointAdd.X86_64
