import Proofs.Ed25519Sign.X86ExpandAdmission

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint stackRegion_slice frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Expand.X86_64 (Invocation expandImage hashOffset)
open Crypto.X86_64.FieldReplay (loaded)

abbrev expandEntered (s : Cpu) := childEntry .expand (entered s)

set_option maxRecDepth 12000

private theorem EntryInput.expandCanonical {profile base scope s}
    (c : EntryInput profile base scope s) : X86.canonical (childBase base .expand) = true := by
  apply c.canonical
  apply Or.inl
  apply c.expandOwned
  simpa only [BitVec.add_zero] using caller_region_contains_offset (expandText profile base)
    c.expandValid 0 (by cases profile <;> change 0 < byteLength (expandImage _) <;> decide +kernel)

private theorem EntryInput.childGeometry {profile base scope s} (c : EntryInput profile base scope s) :
    (expandEntered s).rip = childBase base .expand ∧ (expandEntered s).ms = none ∧
      (expandEntered s).regs.get .rsp = s.regs.get .rsp - 544#64 ∧
      (expandEntered s).regs.get .rdi = s.regs.get .rdi ∧
      (expandEntered s).regs.get .rsi = s.regs.get .rsp - 536#64 ∧
      (expandEntered s).regs.get .rbx = s.regs.get .rsi ∧
      (expandEntered s).regs.get .rbp = s.regs.get .rdx ∧
      (expandEntered s).regs.get .r12 = modulusBase base := by
  have first := entered_shape s
  rw [show expandEntered s = _ from expand_child_effect base (entered s)
    (first.2.1.trans (congrArg (· + 17#64) c.pc)) (first.1.trans c.live) c.expandCanonical]
  simp (config := {decide := true}) [first.2.2.1, first.1, c.live,
    Regs.get_set_ne, Regs.get_set_same, BitVec.sub_sub]

private theorem EntryInput.expandOutput {profile base scope s} (c : EntryInput profile base scope s) :
    Crypto.Ed25519.Expand.X86_64.outputRegion (expandEntered s) = regionSlice (frame s) 1176 64 := by
  rw [show regionSlice (frame s) 1176 64 = _ from stackRegion_slice (s.regs.get .rsp) 1712 1176 64 (by decide)]
  simp [Crypto.Ed25519.Expand.X86_64.outputRegion, c.childGeometry.2.2.2.2.1]

private theorem EntryInput.expandFrame {profile base scope s} (c : EntryInput profile base scope s) :
    Crypto.Ed25519.Expand.X86_64.frameRegion (expandEntered s) = regionSlice (frame s) 8 1160 := by
  rw [show regionSlice (frame s) 8 1160 = _ from stackRegion_slice (s.regs.get .rsp) 1712 8 1160 (by decide)]
  simp [Crypto.Ed25519.Expand.X86_64.frameRegion, Crypto.HMACSHA256.stackRegion,
    c.childGeometry.2.2.1, BitVec.sub_sub]

private theorem EntryInput.expandReturn {profile base scope s} (c : EntryInput profile base scope s) :
    Crypto.Ed25519.Expand.X86_64.linkRegion (expandEntered s) = regionSlice (frame s) 1168 8 := by
  rw [show regionSlice (frame s) 1168 8 = _ from stackRegion_slice (s.regs.get .rsp) 1712 1168 8 (by decide)]
  simp [Crypto.Ed25519.Expand.X86_64.linkRegion, c.childGeometry.2.2.1]

private theorem EntryInput.expandSeed {profile base scope s} (c : EntryInput profile base scope s) :
    Crypto.Ed25519.Expand.X86_64.seedRegion (expandEntered s) = seedRegion s := by
  simp [Crypto.Ed25519.Expand.X86_64.seedRegion, seedRegion, c.childGeometry.2.2.2.1]

private theorem EntryInput.expandStable {profile base scope s} (c : EntryInput profile base scope s)
    {events} (front : Replay scope s events (expandEntered s)) {region : Region}
    (owned : ∀ p, region.Contains p → scope.shared p) :
    ∀ p, region.Contains p → (expandEntered s).mem.read p = s.mem.read p :=
  fun p h => front.frame p (c.sharedStable _ (owned p h))

private theorem EntryInput.expandOutputInside {profile base scope s} (c : EntryInput profile base scope s) :
    ∀ p, (Crypto.Ed25519.Expand.X86_64.outputRegion (expandEntered s)).Contains p → (frame s).Contains p := by
  rw [c.expandOutput]
  exact c.framePart _ _ (by dsimp [frame]; decide)

private theorem EntryInput.expandFrameInside {profile base scope s} (c : EntryInput profile base scope s) :
    ∀ p, (Crypto.Ed25519.Expand.X86_64.frameRegion (expandEntered s)).Contains p → (frame s).Contains p := by
  rw [c.expandFrame]
  exact c.framePart _ _ (by dsimp [frame]; decide)

private theorem EntryInput.expandReturnInside {profile base scope s} (c : EntryInput profile base scope s) :
    ∀ p, (Crypto.Ed25519.Expand.X86_64.linkRegion (expandEntered s)).Contains p → (frame s).Contains p := by
  rw [c.expandReturn]
  exact c.framePart _ _ (by dsimp [frame]; decide)

private theorem EntryInput.frameApart {profile base scope s} (c : EntryInput profile base scope s)
    {region : Region} (owned : ∀ p, region.Contains p → scope.shared p) :
    (frame s).Disjoint region :=
  fun p hit => c.sharedStable p (owned p hit.2) (c.frameOwned p hit.1)

private theorem EntryInput.expandStackNat {profile base scope s} (c : EntryInput profile base scope s) :
    ((expandEntered s).regs.get .rsp).toNat + 544 = (s.regs.get .rsp).toNat := by
  rw [c.childGeometry.2.2.1]
  exact frame_base_end _ 544 (by have := c.stackSpace; omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
def EntryInput.expandCall {profile base scope s} (c : EntryInput profile base scope s) {events}
    (front : Replay scope s events (expandEntered s))
    (link : (expandEntered s).mem.readSize .q ((expandEntered s).regs.get .rsp) = base + 38#64) :
    Invocation (childBase base .expand) (expandProfile profile) := by
  let cpu := expandEntered s
  have exactSHA : Crypto.Ed25519.Expand.X86_64.shaImage (expandProfile profile) (childBase base .expand) =
      shaText profile base := by simp [Crypto.Ed25519.Expand.X86_64.shaImage, shaText, sha_from_expand]
  have sameSeed := c.expandStable front c.seedOwned
  have rootImage : loaded (expandImage (expandProfile profile)) (childBase base .expand) cpu := by
    intro j good
    change UInt8.ofBitVec (cpu.mem.read (childBase base .expand + BitVec.ofNat 64 j)) = _
    exact (congrArg UInt8.ofBitVec (c.expandStable front c.expandOwned _
      (caller_region_contains_offset _ c.expandValid j good))).trans (c.expandImageAt j good)
  have shaImage := shaImage_transfer c.shaImageAt c.shaValid (c.expandStable front c.shaOwned)
  refine { cpu := cpu
           seed := c.seed
           authority := c.physical
           pc := c.childGeometry.1
           live := c.childGeometry.2.1
           seedValid := c.expandSeed.symm ▸ c.seedValid
           outputValid := c.expandOutput.symm ▸ regionSlice_valid _ _ _ c.frameValid (by dsimp [frame]; decide)
           outputAligned := ?_
           stackSpace := by change 1160 ≤ ((expandEntered s).regs.get .rsp).toNat; have := c.expandStackNat; have := c.stackSpace; omega
           stackAligned := by change ((expandEntered s).regs.get .rsp).toNat % 16 = 8; have := c.expandStackNat; have := c.stackAligned; omega
           linkValid := c.expandReturn.symm ▸ regionSlice_valid _ _ _ c.frameValid (by dsimp [frame]; decide)
           rootValid := c.expandValid
           shaValid := exactSHA.symm ▸ c.shaValid
           outputSeed := ?_
           outputFrame := ?_
           outputLink := ?_
           outputRoot := ?_
           outputSHA := ?_
           frameSeed := ?_
           frameRoot := ?_
           frameSHA := ?_
           canon := ?_
           readSeed := c.expandSeed.symm ▸ c.readSeed
           readLink := fun p h => c.readFrame p (c.expandReturnInside p h)
           readFrame := fun p h => c.readFrame p (c.expandFrameInside p h)
           readSHA := exactSHA.symm ▸ c.readSHA
           readClamp := ?_
           writeFrame := fun p h => c.writeFrame p (c.expandFrameInside p h)
           writeOutput := fun p h => c.writeFrame p (c.expandOutputInside p h)
           execRoot := c.execExpand
           execSHA := exactSHA.symm ▸ c.execSHA
           linkCanonical := ?_
           rootCode := rootImage
           shaCode := (sha_from_expand profile base).symm ▸ shaImage
           seedBytes := ?_ }
  · rw [show cpu.regs.get .rsi = _ from c.childGeometry.2.2.2.2.1]
    have noWrap := frame_base_end (s.regs.get .rsp) 536 (by have := c.stackSpace; omega)
    have := c.stackAligned
    change (s.regs.get .rsp - BitVec.ofNat 64 536).toNat % 8 = 0
    omega
  · rw [c.expandSeed]
    exact fun p h => c.frameApart c.seedOwned p ⟨c.expandOutputInside p h.1, h.2⟩
  · rw [c.expandOutput, c.expandFrame]
    exact fun p h => regionSlices_disjoint _ 8 1160 1176 64 c.frameValid (by dsimp [frame]; decide) (by dsimp [frame]; decide) p ⟨h.2, h.1⟩
  · rw [c.expandOutput, c.expandReturn]
    exact fun p h => regionSlices_disjoint _ 1168 8 1176 64 c.frameValid (by dsimp [frame]; decide) (by dsimp [frame]; decide) p ⟨h.2, h.1⟩
  · exact fun p h => c.frameApart c.expandOwned p ⟨c.expandOutputInside p h.1, h.2⟩
  · rw [exactSHA]
    exact fun p h => c.frameApart c.shaOwned p ⟨c.expandOutputInside p h.1, h.2⟩
  · rw [c.expandSeed]
    exact fun p h => c.frameApart c.seedOwned p ⟨c.expandFrameInside p h.1, h.2⟩
  · exact fun p h => c.frameApart c.expandOwned p ⟨c.expandFrameInside p h.1, h.2⟩
  · rw [exactSHA]
    exact fun p h => c.frameApart c.shaOwned p ⟨c.expandFrameInside p h.1, h.2⟩
  · intro p held
    apply c.canonical
    rcases held with ⟨h | h | h | h⟩ | ⟨h | h⟩
    · exact .inl (c.seedOwned p (c.expandSeed ▸ h))
    · exact .inr (c.frameOwned p (c.expandReturnInside p h))
    · exact .inl (c.expandOwned p h)
    · exact .inl (c.shaOwned p (exactSHA ▸ h))
    · exact .inr (c.frameOwned p (c.expandOutputInside p h))
    · exact .inr (c.frameOwned p (c.expandFrameInside p h))
  · intro j limited
    apply c.readFrame
    apply c.expandOutputInside
    exact caller_region_contains_offset _ (c.expandOutput.symm ▸ regionSlice_valid _ _ _ c.frameValid
      (by decide : 1176 + 64 ≤ 1712)) j (by change j < 64; rcases limited with rfl | rfl <;> decide)
  · rw [link]
    apply c.canonical
    exact .inl (c.rootOwned _ (caller_region_contains_offset _ c.rootValid 38 (by change 38 < byteLength image; decide +kernel)))
  · intro i
    rw [show cpu.regs.get .rdi = _ from c.childGeometry.2.2.2.1]
    exact (sameSeed _ (caller_region_contains_offset _ c.seedValid i.val i.isLt)).trans (c.seedBytes i)

#print axioms EntryInput.expandCall

open Crypto.X86_64 (savedReg Event)
open Crypto.Ed25519.Expand.X86_64 (NativeResult paired ownedCode blockObservation_eq_scalar)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.SHA512Blocks.X86_64.Caller (Routine)
open Crypto.Ed25519.PublicKey.X86_64 (callerEnter_tracePublic)

private theorem EntryInput.expandProtected {profile base scope s}
    (c : EntryInput profile base scope s) {events} (front : Replay scope s events (expandEntered s))
    (link : (expandEntered s).mem.readSize .q ((expandEntered s).regs.get .rsp) = base + 38#64) :
    ∀ p, (c.expandCall front link).scope.protected p → scope.protected p := by
  intro p held
  rcases held with ⟨h | h | h | h⟩ | ⟨h | h⟩
  · exact .inl (c.seedOwned p (c.expandSeed ▸ h))
  · exact .inr (c.frameOwned p (c.expandReturnInside p h))
  · exact .inl (c.expandOwned p h)
  · apply Or.inl
    apply c.shaOwned
    change (⟨childBase base .expand + hashOffset (expandProfile profile), 2624⟩ : Region).Contains p at h
    rwa [sha_from_expand] at h
  · exact .inr (c.frameOwned p (c.expandOutputInside p h))
  · exact .inr (c.frameOwned p (c.expandFrameInside p h))

private theorem EntryInput.expandExclusive {profile base scope s}
    (c : EntryInput profile base scope s) {events} (front : Replay scope s events (expandEntered s))
    (link : (expandEntered s).mem.readSize .q ((expandEntered s).regs.get .rsp) = base + 38#64) :
    ∀ p, (c.expandCall front link).scope.exclusive p → scope.exclusive p := by
  rintro p (out | stack)
  · exact c.frameOwned p (c.expandOutputInside p out)
  · exact c.frameOwned p (c.expandFrameInside p stack)

private theorem EntryInput.expandCodeOwned {profile base scope s} (c : EntryInput profile base scope s) :
    ∀ r, ownedCode (expandProfile profile) (childBase base .expand) scope r := by
  intro r
  cases r with
  | none =>
    intro j h
    exact .inl (c.expandOwned _ (caller_region_contains_offset _ c.expandValid j h))
  | some routine =>
    intro j h
    have width : routine.offset + routine.width ≤ 2624 := by cases routine <;> decide +kernel
    apply Or.inl
    apply c.shaOwned
    rw [Routine.address, sha_from_expand, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.shaValid _ (by change routine.offset + j < 2624; omega)

structure Expanded {profile : LinkProfile} {base : Val} {scope : BorrowScope} {s : Cpu}
    (c : EntryInput profile base scope s) (out : Cpu) : Prop where
  pc : out.rip = base + 38#64
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp - 536#64
  message : out.regs.get .rbx = s.regs.get .rsi
  signature : out.regs.get .rbp = s.regs.get .rdx
  modulus : out.regs.get .r12 = modulusBase base
  scalar : ∀ i : Fin 32, out.mem.read (out.regs.get .rsp + BitVec.ofNat 64 i.val) =
    (Crypto.Reference.Ed25519ExpandRFC.reference c.seed).1[i.val].toBitVec
  noncePrefix : ∀ i : Fin 32, out.mem.read (out.regs.get .rsp + BitVec.ofNat 64 (32 + i.val)) =
    (Crypto.Reference.Ed25519ExpandRFC.reference c.seed).2[i.val].toBitVec
  frame : ∀ p, ¬(regionSlice (frame s) 8 1160).Contains p →
    ¬(regionSlice (frame s) 1168 8).Contains p →
    ¬(regionSlice (frame s) 1176 64).Contains p → out.mem.read p = (entered s).mem.read p

open Crypto.X86_64 (ObservedByte) in
private theorem EntryInput.expand_frame {profile base scope s} (c : EntryInput profile base scope s)
    {front events out} (borrowing : Replay scope s front (expandEntered s))
    (link : (expandEntered s).mem.readSize .q ((expandEntered s).regs.get .rsp) = base + 38#64)
    (run : Crypto.Ed25519.Expand.X86_64.Replay (expandProfile profile) (childBase base .expand)
      (c.expandCall borrowing link).granted (expandEntered s) events out)
    (p : Val) (a : ¬(regionSlice (frame s) 8 1160).Contains p)
    (b : ¬(regionSlice (frame s) 1168 8).Contains p)
    (d : ¬(regionSlice (frame s) 1176 64).Contains p) :
    out.mem.read p = (entered s).mem.read p := by
  have first := entered_shape s
  have sp : (entered s).regs.get .rsp = s.regs.get .rsp - 536#64 := by
    rw [first.2.2.1, Regs.get_set_same]
  have cursor : (entered s).rip = base + 17#64 := by rw [first.2.1, c.pc]
  have awake := first.1.trans c.live

  have cell :
      (regionSlice (frame s) 1168 8).base = (entered s).regs.get .rsp - 8#64 := by
    rw [sp, BitVec.sub_sub]
    exact congrArg Region.base (stackRegion_slice _ 1712 1168 8 (by decide))
  have good : 8 ≤ (p - ((entered s).regs.get .rsp - 8#64)).toNat := by
    rw [← cell]
    exact Crypto.ARM64.Imported.caller_outside_delta _ (regionSlice_valid _ _ _ c.frameValid (by change 1176 ≤ 1712; decide)) p b
  have push := child_dispatch_frame .expand base (entered s) cursor awake c.expandCanonical p good
  refine (run.frame p (fun e member wrote => ?_)).trans push
  have owns := (run.borrowed (c.expandCall borrowing link).scoped e member).2.1 p wrote
  rcases owns with output | stack
  · exact d (c.expandOutput ▸ output)
  · exact a (c.expandFrame ▸ stack)

private theorem EntryInput.expanded {profile base scope s} (c : EntryInput profile base scope s)
    {events out} (front : Replay scope s events (expandEntered s))
    (link : (expandEntered s).mem.readSize .q ((expandEntered s).regs.get .rsp) = base + 38#64)
    (r : NativeResult (c.expandCall front link) out) {tail}
    (run : Crypto.Ed25519.Expand.X86_64.Replay (expandProfile profile) (childBase base .expand)
      (c.expandCall front link).granted (expandEntered s) tail out) : Expanded c out := by
  have sp : out.regs.get .rsp = s.regs.get .rsp - 536#64 := by
    rw [r.abi.stack]
    change (expandEntered s).regs.get .rsp + 8#64 = _
    rw [c.childGeometry.2.2.1]
    have offset : -544#64 + 8#64 = -536#64 := rfl
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, offset, ← BitVec.sub_eq_add_neg]
  refine ⟨r.abi.returnPC.trans link, r.abi.live, sp,
    (r.abi.saved ⟨0, by decide⟩).trans c.childGeometry.2.2.2.2.2.1,
    (r.abi.saved ⟨1, by decide⟩).trans c.childGeometry.2.2.2.2.2.2.1,
    (r.abi.saved ⟨2, by decide⟩).trans c.childGeometry.2.2.2.2.2.2.2, ?_, ?_,
    c.expand_frame front link run⟩
  · intro i
    rw [sp, ← c.childGeometry.2.2.2.2.1]
    exact r.scalar i
  · intro i
    rw [sp, ← c.childGeometry.2.2.2.2.1]
    exact r.noncePrefix i

set_option maxHeartbeats 8000000 in
theorem expand_pair {profile base scopeA scopeB s t}
    (a : EntryInput profile base scopeA s) (b : EntryInput profile base scopeB t)
    (sameStack : s.regs.get .rsp = t.regs.get .rsp) (sameSeedAddress : s.regs.get .rdi = t.regs.get .rdi) :
    ∃ events outA outB, Replay scopeA s events outA ∧ Replay scopeB t events outB ∧
      Expanded a outA ∧ Expanded b outB ∧ events.length ≤ 25045 := by
  obtain ⟨eA, savedA, countA, traceA⟩ := a.localEntry
  obtain ⟨eB, savedB, _, traceB⟩ := b.localEntry
  have saveTrace : eA = eB := by
    rw [traceA, traceB, blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerEnter_tracePublic 488 7 (a.pc.trans b.pc.symm) sameStack a.live b.live
  obtain ⟨dispatchA, _, stackA, linkA, liveA⟩ := a.localDispatch savedA
  obtain ⟨dispatchB, _, stackB, linkB, liveB⟩ := b.localDispatch savedB
  let trace := dispatchTrace .expand base ((entered s).regs.get .rsp)
  have sameTrace : dispatchTrace .expand base ((entered t).regs.get .rsp) = trace := by
    unfold trace
    rw [(entered_shape t).2.2.1, (entered_shape s).2.2.1, Regs.get_set_same, Regs.get_set_same, sameStack]
  have frontA := savedA.append dispatchA
  have frontB := (saveTrace.symm ▸ savedB).append (sameTrace ▸ dispatchB)
  let callA := a.expandCall frontA linkA
  let callB := b.expandCall frontB linkB
  have agrees := show callA.PubliclyAgrees callB from
    ⟨stackA.trans ((congrArg (· - 544#64) sameStack).trans stackB.symm),
    a.childGeometry.2.2.2.1.trans (sameSeedAddress.trans b.childGeometry.2.2.2.1.symm),
    a.childGeometry.2.2.2.2.1.trans ((congrArg (· - 536#64) sameStack).trans b.childGeometry.2.2.2.2.1.symm),
    linkA.trans linkB.symm⟩
  obtain ⟨tail, outA, outB, ranA, ranB, resultA, resultB, countTail⟩ := paired agrees
  have scopedA := callA.scoped
  have scopedB := callB.scoped
  have rightsA : ScopedAuthority scopeA callA.granted :=
    ⟨fun p h => a.expandProtected frontA linkA p (scopedA.read p h),
      fun p h => a.expandExclusive frontA linkA p (scopedA.write p h),
      fun p h => a.expandProtected frontA linkA p (scopedA.exec p h)⟩
  have rightsB : ScopedAuthority scopeB callB.granted :=
    ⟨fun p h => b.expandProtected frontB linkB p (scopedB.read p h),
      fun p h => b.expandExclusive frontB linkB p (scopedB.write p h),
      fun p h => b.expandProtected frontB linkB p (scopedB.exec p h)⟩
  refine ⟨_, _, _, frontA.append (Replay.ofExpand ranA rightsA a.expandCodeOwned),
    frontB.append (Replay.ofExpand ranB rightsB b.expandCodeOwned),
    a.expanded frontA linkA resultA ranA, b.expanded frontB linkB resultB ranB, ?_⟩
  have width : (dispatchTrace .expand base ((entered s).regs.get .rsp)).length = 5 := rfl
  simp only [List.length_append, countA, width]
  omega

#print axioms expand_pair

end Crypto.Ed25519.Sign.X86_64
