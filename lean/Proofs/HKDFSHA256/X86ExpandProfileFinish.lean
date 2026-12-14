import Proofs.HKDFSHA256.X86ExpandProfileFinishGrants
import Proofs.HKDFSHA256.X86ExpandProfileKey

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline EthLib.Cryptography.Hash
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 6300000

theorem ProfileExpandCaller.finish_block {fast os base au s b prk info length i head ready}
    (g : ProfileExpandCaller fast os base au s b prk info length) (room : ExpandRoom b info length)
    (loaded : expand.Loaded (routineAddress base expand) ready.mem.read)
    (stableCode : ∀ p, expandProfileCode fast os base p → ready.mem.read p = s.mem.read p)
    (inv : LoopInvariant base b s head prk info length i)
    (body : MessageReady base b s head ready prk info i) :
    let called := expandFinishState base ready
    let inner := hkdfBlockInner prk info i b.scratch.bytes
    ∃ out after, ∃ nested : ProfileFinishBody fast os (routineAddress base finish)
        (enteredFrame .finish called) after inner (hmacKey prk) (b.scratch.bytes - 8) au,
      LinkedExecution base (expandProfileAuthority fast os base b s au) ready (rangeEvents finishCallCode ready) called ∧
      ProfileFinishCaller fast os (routineAddress base finish) called inner (hmacKey prk) (b.scratch.bytes - 8) au ∧
      ProfileFinishLocalSteps fast os (routineAddress base finish) called after out inner (hmacKey prk) (b.scratch.bytes - 8) au nested ∧
      NestedScope (profileFinishScope fast os (routineAddress base finish) called (b.scratch.bytes - 8))
        (expandProfileScope fast os base b s) ∧
      (∀ p, ¬ (expandProfileScope fast os base b s).exclusive p → out.mem.read p = called.mem.read p) ∧
      DigestReady base b s head out prk info length i := by
  let c := g.localMemory
  let depth := expandCalleeSpan fast
  let called := expandFinishState base ready
  let inner := hkdfBlockInner prk info i b.scratch.bytes
  have scratch : ready.regs.get .r12 = b.scratch.base :=
    (body.kept _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)).trans inv.scratch
  have args := finish_arguments (base := base) scratch body.sp body.live body.df
  have atFinish : canonical (routineAddress base finish) = true := by
    have nonempty : 0 < (Crypto.HMACSHA256.FinishProfile.x86Finish os fast).image.size := by
      cases os <;> cases fast <;> decide +kernel
    have hit := caller_region_contains_offset (expandProfileFinishText fast os base) g.finishValid 0 nonempty
    exact g.code_canonical (.inr (.inr (.inl (by simpa only [expandProfileFinishText, profileFinishText,
      (show BitVec.ofNat 64 0 = 0#64 from rfl), BitVec.add_zero] using hit))))
  have call := expand_finish_fetched ready body.pc body.live body.df loaded c.text atFinish
    (by rw [body.sp]; exact c.call_push)
  have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have writtenInside (p : Val) (hit : InnerWrites b info i p) : b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by omega) p (inner_writes_subset c.valid room i p hit)
  have apart (p : Val) (hit : b.stack.Contains p) : ¬ InnerWrites b info i p :=
    fun on => c.valid.stackScratch p ⟨hit, writtenInside p on⟩
  have addrKey : (regionSlice b.stack (depth + 8) 64).base = localStack s := congrArg Region.base (c.top_slice 8 64 (by first | decide | omega))
  have keyInside (j : Fin 64) : (regionSlice b.stack (depth + 8) 64).Contains (localStack s + BitVec.ofNat 64 j.val) := by
    rw [← addrKey]
    exact caller_region_contains_offset _ (c.slice_valid (depth + 8) 64 (by first | decide | omega)) j.val j.isLt
  have beforeKey (j : Fin 64) :
      ready.mem.read (localStack s + BitVec.ofNat 64 j.val) = (hmacKey prk)[j.val].toBitVec :=
    (body.frame.read8 (apart _ (c.stack_inside (depth + 8) 64 (by first | decide | omega) (keyInside j)))).trans (inv.keyAt j)
  have pushFrame (p : Val) (off : ¬ (regionSlice b.stack depth 8).Contains p) :
      called.mem.read p = ready.mem.read p := by
    rw [args.memory]
    apply store64_outside
    have delta := caller_outside_delta _ (c.slice_valid depth 8 (by first | decide | omega)) p off
    rw [show depth = expandCalleeSpan fast + 0 from rfl, c.call_slot] at delta
    exact delta
  have before (p : Val) (on : (regionSlice b.stack depth 8).Contains p) : b.stack.Contains p :=
    c.stack_inside depth 8 (by first | decide | omega) on
  have fits : 8 + (b.scratch.bytes - 8) ≤ b.scratch.bytes := by omega
  have typed : Crypto.HMACSHA256.EncodedByteList (byteView called.mem) (called.regs.get .rdi) inner := by
    rw [show called.regs.get .rdi = _ from args.input]
    apply body.encoded.preserved (hkdfBlockInner_layout _ _ _ _ room.scratch) (le_refl _)
      (regionSlice_valid b.scratch 8 (b.scratch.bytes - 8) c.valid.scratch fits)
    intro p hit
    exact congrArg (fun v => some (none, v)) (pushFrame p (fun h =>
      c.valid.stackScratch p ⟨before p h, regionSlice_inside _ _ _ c.valid.scratch fits p hit⟩))
  have key (j : Fin 64) : called.mem.read (called.regs.get .rsi + BitVec.ofNat 64 j.val) = (hmacKey prk)[j.val].toBitVec := by
    rw [show called.regs.get .rsi = _ from args.key]
    apply Eq.trans (pushFrame _ _) (beforeKey j)
    intro hit
    exact regionSlices_disjoint _ depth 8 (depth + 8) 64 c.valid.stack (by first | decide | omega)
      (c.stack_bytes.symm ▸ (by first | decide | omega)) _ ⟨hit, keyInside j⟩
  have callSp : called.regs.get .rsp = s.regs.get .rsp - 160#64 := by
    rw [args.sp, localStack, BitVec.sub_sub]
    rfl
  have callPC : called.rip = routineAddress base finish := rfl
  have same (p : Val) (code : expandProfileCode fast os base p) : called.mem.read p = s.mem.read p :=
    (pushFrame p (fun hit => g.workspace_no_code (before p hit) code)).trans (stableCode p code)
  obtain ⟨grant, scope⟩ := g.finish_resources inner (hmacKey prk) (hkdfBlockInner_layout _ _ _ _ room.scratch)
    (le_refl _) (hkdfBlockInner_hash_length _ _ _ _ c.data.infoLength) typed key callPC args.live args.df
    args.input args.key args.output callSp args.link same
  obtain ⟨out, after, nested, localRun, done, doneFrame⟩ := profile_finish_serial grant
  have df := localRun.direction
  let writtenWork := regionSlice b.stack 0 (depth + 8)
  let digest := regionSlice b.stack (depth + 72) 32
  have footprint : profileFinishWorkspace fast called = regionSlice b.stack 0 depth := by
    rw [c.stack_slice 0 depth (Nat.zero_le _)]
    unfold profileFinishWorkspace Crypto.HMACSHA256.stackRegion
    rw [callSp, BitVec.sub_sub, ← BitVec.ofNat_add]
    simp [depth, expandCalleeSpan, Nat.add_comm]
  have workPart (p : Val) (on : (regionSlice b.stack 0 depth).Contains p) : writtenWork.Contains p :=
    Crypto.HMACSHA256.regionSlice_subset _ 0 depth 0 (depth + 8) c.valid.stack (by omega) (by omega)
      (by rw [c.stack_bytes]; unfold depth; omega) p on
  have returnPart (p : Val) (on : (regionSlice b.stack depth 8).Contains p) : writtenWork.Contains p :=
    Crypto.HMACSHA256.regionSlice_subset _ depth 8 0 (depth + 8) c.valid.stack (by omega) (by omega)
      (by rw [c.stack_bytes]; unfold depth; omega) p on
  have digestRegion : finishMac called = digest := by
    unfold digest
    rw [c.top_slice 72 32 (by first | decide | omega)]
    change (⟨called.regs.get .rdx, 32⟩ : Region) = _
    rw [args.output]
    simp only [localStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  let modified := fun p => writtenWork.Contains p ∨ digest.Contains p
  have modifiedIn (p : Val) (on : modified p) : b.stack.Contains p :=
    on.elim (c.stack_inside _ _ (by unfold depth; omega)) (c.stack_inside _ _ (by unfold depth; omega))
  have frame : MemoryFrame modified (byteView ready.mem) (byteView out.mem) := by
    intro p away
    apply congrArg (fun v => some (none, v))
    exact (doneFrame p (fun hit => away (.inl (workPart p (footprint ▸ hit))))
      (fun hit => away (.inr (digestRegion ▸ hit)))).trans
      (pushFrame p (fun on => away (.inl (returnPart p on))))
  have keep (j : Fin 6) : out.regs.get (savedReg j) = head.regs.get (savedReg j) := by
    have not (r : GPR) (away : ∀ k : Fin 6, savedReg k ≠ r) : savedReg j ≠ r := away j
    have notSP : savedReg j ≠ .rsp := not .rsp (by decide +kernel)
    have not0 : savedReg j ≠ .rax := not .rax (by decide +kernel)
    have not1 : savedReg j ≠ .rdi := not .rdi (by decide +kernel)
    have not2 : savedReg j ≠ .rsi := not .rsi (by decide +kernel)
    have not3 : savedReg j ≠ .rdx := not .rdx (by decide +kernel)
    have not4 : savedReg j ≠ .r8 := not .r8 (by decide +kernel)
    refine (done.saved j).trans (Eq.trans ?_ (body.kept _ not0 not1 not4))
    simp only [called, expandFinishState, Cpu.setRip, Cpu.push, Cpu.setReg, Cpu.writeMem, Value.writeView_q,
      Regs.get_set_ne _ _ _ _ notSP.symm, Regs.get_set_ne _ _ _ _ not1.symm, Regs.get_set_ne _ _ _ _ not2.symm,
      Regs.get_set_ne _ _ _ _ not3.symm]
  have stack : out.regs.get .rsp = localStack s := by rw [done.stack, args.sp, BitVec.sub_add_cancel]
  have cut (off size : Nat) (lo : depth + 8 ≤ off) (hi : off + size ≤ depth + 72 ∨ depth + 104 ≤ off)
      (within : off + size ≤ depth + 168) (p : Val) (on : (regionSlice b.stack off size).Contains p) : ¬ modified p := by
    rintro (a | b')
    · exact regionSlices_disjoint _ 0 (depth + 8) off size c.valid.stack (by simpa only [Nat.zero_add] using lo) (c.stack_bytes.symm ▸ within) p ⟨a, on⟩
    · rcases hi with left | right
      · exact regionSlices_disjoint _ off size (depth + 72) 32 c.valid.stack left (c.stack_bytes.symm ▸ (by first | decide | omega)) p ⟨on, b'⟩
      · exact regionSlices_disjoint _ (depth + 72) 32 off size c.valid.stack right (c.stack_bytes.symm ▸ within) p ⟨b', on⟩
  have scratchStable (p : Val) (on : b.scratch.Contains p) : ¬ modified p :=
    fun h => c.valid.stackScratch p ⟨modifiedIn p h, on⟩
  refine ⟨out, after, nested, call, grant, localRun, scope, ?_,
    ⟨done.pc.trans args.link, stack, done.live, df, keep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p off
    exact doneFrame p (fun hit => off (scope.exclusive p (.inl hit))) (fun hit => off (scope.exclusive p (.inr hit)))
  · intro j
    exact (frame.read8 (cut (depth + 8) 64 (by first | decide | omega) (.inl (by first | decide | omega)) (by first | decide | omega) _ (keyInside j))).trans (beforeKey j)
  · intro j
    have on : b.scratch.Contains (b.scratch.base + 128#64 + BitVec.ofNat 64 j.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.valid.scratch _ (by have := j.isLt; omega)
    exact (frame.read8 (scratchStable _ on)).trans
      ((body.frame.read8 (inner_writes_disjoint_info c.valid room i j)).trans (inv.infoAt j))
  · intro j
    have mac := done.digest
    rw [show called.regs.get .rdx = _ from args.output] at mac
    exact hkdf_digest_byte prk info i b.scratch.bytes _ _ mac j
  · have reg := c.progress_slice
    have eq : (regionSlice b.stack (depth + 104) 8).base = progressCell s := congrArg Region.base reg
    rw [byteView_read64]
    have outer : MemoryFrame (fun p => InnerWrites b info i p ∨ modified p) (byteView head.mem) (byteView out.mem) :=
      body.frame.append frame
    rw [← eq]
    have mem := outer.read_word (regionSlice b.stack (depth + 104) 8) (c.slice_valid (depth + 104) 8 (by first | decide | omega)) (fun p on => by
      rintro (a | b')
      · exact apart p (c.stack_inside (depth + 104) 8 (by first | decide | omega) on) a
      · exact cut (depth + 104) 8 (by first | decide | omega) (.inr (by first | decide | omega)) (by first | decide | omega) p on b') 0 (by change 8 ≤ 8; decide)
    rw [BitVec.add_zero] at mem
    rw [mem, eq, ← byteView_read64 head.mem]
    exact inv.produced
  · rw [byteView_read64]
    have h := body.frame.read_word (regionSlice b.scratch 8 8)
      (regionSlice_valid _ _ _ c.valid.scratch (by omega)) (inner_writes_disjoint_size c.valid room i)
      0 (by change 8 ≤ 8; decide)
    simp only [regionSlice, BitVec.add_zero] at h
    exact (frame.read_word b.scratch c.valid.scratch scratchStable 8 (by omega)).trans
      (h.trans ((byteView_read64 _ _).symm.trans inv.innerSize))
  · intro p on
    exact (frame.read8 (fun h => c.valid.stackOutput p ⟨modifiedIn p h, on⟩)).trans
      (body.frame.read8 (fun h => c.valid.scratchOutput p ⟨writtenInside p h, on⟩))
  · intro p on
    exact (frame.read8 (cut (depth + 112) 48 (by first | decide | omega) (.inr (by first | decide | omega)) (by first | decide | omega) p (c.saved_slice ▸ on))).trans
      ((body.frame.read8 (apart p (c.saved_inside p on))).trans (inv.spills p on))
  · intro p offStack offScratch offOutput
    exact (frame.read8 (fun h => offStack (modifiedIn p h))).trans ((body.frame.read8 (fun h =>
      offScratch (inner_writes_subset c.valid room i p h))).trans (inv.frame p offStack offScratch offOutput))

  · apply body.encoded.preserved (hkdfBlockInner_layout _ _ _ _ room.scratch) (le_refl _)
      (regionSlice_valid _ _ _ c.valid.scratch fits)
    intro p hit
    exact frame p (scratchStable p (regionSlice_inside _ _ _ c.valid.scratch fits p hit))

end Crypto.HKDFSHA256.X86_64
