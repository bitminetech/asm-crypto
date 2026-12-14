import Proofs.HKDFSHA256.X86ExpandMessage
import Proofs.HKDFSHA256.X86ExpandFinishResources
import Proofs.HKDFSHA256.BlockDigest

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline EthLib.Cryptography.Hash
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution finish finish_execution_from_caller finishNativeEvents
  finishWorkspace finishMac rangeEvents store64_outside enteredFrame)

set_option maxRecDepth 8192
set_option maxHeartbeats 6300000

structure DigestReady (base : Val) (b : ExpandBuffers) (s head out : Cpu) (prk info : ByteList)
    (length i : Nat) : Prop where
  pc : out.rip = routineAddress base expand + 0x199#64
  sp : out.regs.get .rsp = localStack s
  live : out.ms = none
  df : out.flags.df = false
  kept : ∀ j : Fin 6, out.regs.get (savedReg j) = head.regs.get (savedReg j)
  keyAt : ∀ j : Fin 64, out.mem.read (localStack s + BitVec.ofNat 64 j.val) = (hmacKey prk)[j.val].toBitVec
  infoAt : ∀ j : Fin info.bytes.size, out.mem.read (b.scratch.base + 128#64 + BitVec.ofNat 64 j.val) = info.bytes[j.val]!.toBitVec
  digest : ∀ j : Fin (Hkdf.block prk.bytes info.bytes (i + 1)).size,
    out.mem.read (localStack s + 64#64 + BitVec.ofNat 64 j.val) = (Hkdf.block prk.bytes info.bytes (i + 1))[j.val]!.toBitVec
  produced : out.mem.readSize .q (progressCell s) = BitVec.ofNat 64 (32 * i)
  innerSize : out.mem.readSize .q (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8)
  outputStable : ∀ p, b.output.Contains p → out.mem.read p = head.mem.read p
  spills : ∀ p, (savedFrame s).Contains p → out.mem.read p = (enteredFrame .hkdfExpand s).mem.read p
  frame : ∀ p, ¬ b.stack.Contains p → ¬ (expandScratchWritten b info).Contains p →
    ¬ (expandOutputWritten b length).Contains p → out.mem.read p = s.mem.read p
  scratchInner : Crypto.HMACSHA256.EncodedByteList (byteView out.mem) (b.scratch.base + 8#64)
    (hkdfBlockInner prk info i b.scratch.bytes)

theorem ExpandCall.finish_block {base au s b prk info length i head ready events}
    (c : ExpandCall base au s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base au s events ready) (inv : LoopInvariant base b s head prk info length i)
    (body : MessageReady base b s head ready prk info i) :
    ∃ out obs, LinkedExecution base au ready obs out ∧ DigestReady base b s head out prk info length i ∧
      obs = rangeEvents finishCallCode ready ++ finishNativeEvents base (expandFinishState base ready)
        (hkdfBlockInner prk info i b.scratch.bytes) (hmacKey prk) := by
  let called := expandFinishState base ready
  let inner := hkdfBlockInner prk info i b.scratch.bytes
  have scratch : ready.regs.get .r12 = b.scratch.base :=
    (body.kept _ (by decide) (by decide) (by decide)).trans inv.scratch
  have args := finish_arguments (base := base) scratch body.sp body.live body.df
  have call := expand_finish_fetched ready body.pc body.live body.df
    (prior.keeps_routine expand c.loaded (fun j hj => (c.text j hj).2.2)) c.text c.finish_target
    (by rw [body.sp]; exact c.call_push)
  have through := prior.append call
  have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have writtenInside (p : Val) (hit : InnerWrites b info i p) : b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by omega) p (inner_writes_subset c.valid room i p hit)
  have apart (p : Val) (hit : b.stack.Contains p) : ¬ InnerWrites b info i p :=
    fun on => c.valid.stackScratch p ⟨hit, writtenInside p on⟩
  have addrKey : (regionSlice b.stack 704 64).base = localStack s := congrArg Region.base (c.stack_slice 704 64 (by decide))
  have keyInside (j : Fin 64) : (regionSlice b.stack 704 64).Contains (localStack s + BitVec.ofNat 64 j.val) := by
    rw [← addrKey]
    exact caller_region_contains_offset _ (c.slice_valid 704 64 (by decide)) j.val j.isLt
  have beforeKey (j : Fin 64) :
      ready.mem.read (localStack s + BitVec.ofNat 64 j.val) = (hmacKey prk)[j.val].toBitVec :=
    (body.frame.read8 (apart _ (c.stack_inside 704 64 (by decide) (keyInside j)))).trans (inv.keyAt j)
  have pushFrame (p : Val) (off : ¬ (regionSlice b.stack 696 8).Contains p) :
      called.mem.read p = ready.mem.read p := by
    rw [args.memory]
    apply store64_outside
    have delta := caller_outside_delta _ (c.slice_valid 696 8 (by decide)) p off
    rw [c.call_slot] at delta
    exact delta
  have before (p : Val) (on : (regionSlice b.stack 696 8).Contains p) : b.stack.Contains p :=
    c.stack_inside 696 8 (by decide) on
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
    exact regionSlices_disjoint _ 696 8 704 64 c.valid.stack (by decide)
      (c.stack_bytes.symm ▸ (by decide)) _ ⟨hit, keyInside j⟩
  obtain ⟨out, ⟨done⟩⟩ := finish_execution_from_caller base called inner (hmacKey prk) (b.scratch.bytes - 8) au
    (hkdfBlockInner_layout _ _ _ _ room.scratch) (le_refl _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.data.scratchSize)
    (hkdfBlockInner_hash_length _ _ _ _ c.data.infoLength) typed key (c.finish_resources args) rfl args.live
    c.sha_target (c.sha_loaded_after through)
  obtain ⟨ran, df⟩ := done.native (c.finish_fetch args through)
  let work := regionSlice b.stack 0 704
  let digest := regionSlice b.stack 768 32
  have workPart (p : Val) (on : (regionSlice b.stack 0 696).Contains p) : work.Contains p :=
    Crypto.HMACSHA256.regionSlice_subset _ 0 696 0 704 c.valid.stack (by decide) (by decide)
      (c.stack_bytes.symm ▸ (by decide)) p on
  have returnPart (p : Val) (on : (regionSlice b.stack 696 8).Contains p) : work.Contains p :=
    Crypto.HMACSHA256.regionSlice_subset _ 696 8 0 704 c.valid.stack (by decide) (by decide)
      (c.stack_bytes.symm ▸ (by decide)) p on
  let modified := fun p => work.Contains p ∨ digest.Contains p
  have modifiedIn (p : Val) (on : modified p) : b.stack.Contains p :=
    on.elim (c.stack_inside 0 704 (by decide)) (c.stack_inside 768 32 (by decide))
  have frame : MemoryFrame modified (byteView ready.mem) (byteView out.mem) := by
    intro p away
    apply congrArg (fun v => some (none, v))
    refine (done.frame p ?_ ?_).trans (pushFrame p (fun on => away (.inl (returnPart p on))))
    · intro hit
      exact away (.inl (workPart p (args.work c ▸ hit)))
    · intro hit
      have inside : (regionSlice b.stack 768 32).Contains p := by
        rw [← args.digest c]
        exact hit
      exact away (.inr inside)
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
  have stack : out.regs.get .rsp = localStack s := by rw [done.sp, args.sp, BitVec.sub_add_cancel]
  have cut (off size : Nat) (lo : 704 ≤ off) (hi : off + size ≤ 768 ∨ 800 ≤ off)
      (within : off + size ≤ 864) (p : Val) (on : (regionSlice b.stack off size).Contains p) : ¬ modified p := by
    rintro (a | b')
    · exact regionSlices_disjoint _ 0 704 off size c.valid.stack lo (c.stack_bytes.symm ▸ within) p ⟨a, on⟩
    · rcases hi with left | right
      · exact regionSlices_disjoint _ off size 768 32 c.valid.stack left (c.stack_bytes.symm ▸ (by decide)) p ⟨on, b'⟩
      · exact regionSlices_disjoint _ 768 32 off size c.valid.stack right (c.stack_bytes.symm ▸ within) p ⟨b', on⟩
  have scratchStable (p : Val) (on : b.scratch.Contains p) : ¬ modified p :=
    fun h => c.valid.stackScratch p ⟨modifiedIn p h, on⟩
  refine ⟨out, _, call.append ran, ⟨done.link.trans args.link, stack, done.live, df, keep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro j
    exact (frame.read8 (cut 704 64 (by decide) (.inl (by decide)) (by decide) _ (keyInside j))).trans (beforeKey j)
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
    have eq : (regionSlice b.stack 800 8).base = progressCell s := congrArg Region.base reg
    rw [byteView_read64]
    have outer : MemoryFrame (fun p => InnerWrites b info i p ∨ modified p) (byteView head.mem) (byteView out.mem) :=
      body.frame.append frame
    rw [← eq]
    have mem := outer.read_word (regionSlice b.stack 800 8) (c.slice_valid 800 8 (by decide)) (fun p on => by
      rintro (a | b')
      · exact apart p (c.stack_inside 800 8 (by decide) on) a
      · exact cut 800 8 (by decide) (.inr (by decide)) (by decide) p on b') 0 (by change 8 ≤ 8; decide)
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
    exact (frame.read8 (cut 808 48 (by decide) (.inr (by decide)) (by decide) p (c.saved_slice ▸ on))).trans
      ((body.frame.read8 (apart p (c.saved_inside p on))).trans (inv.spills p on))
  · intro p offStack offScratch offOutput
    exact (frame.read8 (fun h => offStack (modifiedIn p h))).trans ((body.frame.read8 (fun h =>
      offScratch (inner_writes_subset c.valid room i p h))).trans (inv.frame p offStack offScratch offOutput))

  · apply body.encoded.preserved (hkdfBlockInner_layout _ _ _ _ room.scratch) (le_refl _)
      (regionSlice_valid _ _ _ c.valid.scratch fits)
    intro p hit
    exact frame p (scratchStable p (regionSlice_inside _ _ _ c.valid.scratch fits p hit))

end Crypto.HKDFSHA256.X86_64
