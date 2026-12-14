import Proofs.HKDFSHA256.ARM64ExpandPadSetup
import Proofs.HKDFSHA256.ARM64ExpandOutput

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside
  regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution routineAddress finishStepBound rangeEvents runRange FinishBody enteredState GrantsPreserved localBodies)
open EthLib.Cryptography.Hash

set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

private theorem ExpandLocalMemory.setup_keeps_info {base s b prk info length code} (c : ExpandLocalMemory base s b prk info length code)
    (room : ExpandRoom b info length) (iteration : Nat) (i : Fin info.bytes.size) :
    ¬ iterationSetup b info iteration (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) := by
  have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have point : (regionSlice b.scratch 128 info.bytes.size).Contains
      (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) :=
    caller_region_contains_offset _ (regionSlice_valid _ _ _ c.valid.scratch (by omega)) _ i.isLt
  have previousBound : (if iteration = 0 then 0 else 32) ≤ 32 := by split <;> decide
  intro hit
  rcases hit with on | on | on
  · exact regionSlices_disjoint _ 16 16 128 info.bytes.size c.valid.scratch (by decide) (by omega) _ ⟨on, point⟩
  · exact regionSlices_disjoint _ 128 info.bytes.size (128 + info.bytes.size) 1 c.valid.scratch
      (by rfl) (by omega) _ ⟨point, on⟩
  · exact regionSlices_disjoint _ 96 _ 128 info.bytes.size c.valid.scratch (by omega) (by omega) _ ⟨on, point⟩

private theorem ExpandLocalMemory.setup_keeps_size {base s b prk info length code} (c : ExpandLocalMemory base s b prk info length code)
    (room : ExpandRoom b info length) (iteration : Nat) (p : Addr)
    (inSize : (regionSlice b.scratch 8 8).Contains p) : ¬ iterationSetup b info iteration p := by
  have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have previousBound : (if iteration = 0 then 0 else 32) ≤ 32 := by split <;> decide
  intro hit
  rcases hit with on | on | on
  · exact regionSlices_disjoint _ 8 8 16 16 c.valid.scratch (by decide) (by omega) p ⟨inSize, on⟩
  · exact regionSlices_disjoint _ 8 8 (128 + info.bytes.size) 1 c.valid.scratch (by omega) (by omega) p ⟨inSize, on⟩
  · exact regionSlices_disjoint _ 8 8 96 _ c.valid.scratch (by decide) (by omega) p ⟨inSize, on⟩

structure InnerObservations (head message : Arm64.State) (iteration : Nat)
    (events : List InstructionObservation) where
  header : Arm64.State
  padStart : Arm64.State
  headerEvents : List InstructionObservation
  addressEvents : List InstructionObservation
  headerObs : HeaderObservations head header iteration headerEvents
  addressObs : AddressObservations header padStart iteration addressEvents
  headerSp : header.sp = head.sp
  headerPC : header.pc = head.pc + (if iteration = 0 then 40#64 else 64#64)
  headerLive : header.status = .Running
  headerRegs : LoopRegisters head header
  padSp : padStart.sp = head.sp
  padPC : padStart.pc = head.pc + 88#64
  padLive : padStart.status = .Running
  padPointer : padStart.readReg64 .x8 = header.readReg64 .x21 + (if iteration = 0 then 64#64 else 32#64)
  keyPointer : padStart.readReg64 .x12 = head.sp + 96#64
  padRun : runRange expand 0x140 16 padStart = some message
  shape : events = (headerEvents ++ addressEvents) ++ rangeEvents expand 0x140 16 padStart

theorem ExpandLocalMemory.inner_format {base s b prk info length head code iteration}
    (c : ExpandLocalMemory base s b prk info length code) (room : ExpandRoom b info length)
    (grants : GrantsPreserved s.mem head.mem)
    (loaded : (expandProgram base).CodeLoaded head.mem) (inv : LoopInvariant base b s head prk info length iteration)
    (more : iteration < hkdfBlockCount length) :
    ∃ out obs, ProfileExpandLocal base head obs out ∧ obs.length ≤ 32 ∧
      out.pc = routineAddress base expand + 0x180#64 ∧ out.sp = localStack s ∧
      out.status = .Running ∧ LoopRegisters head out ∧
      EncodedByteList out.mem (b.scratch.base + 8#64) (hkdfBlockInner prk info iteration b.scratch.bytes) ∧
      (∀ i : Fin info.bytes.size, out.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
        info.bytes[i.val]!.toBitVec) ∧
      out.mem.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8) ∧
      MemoryFrame (expandScratchWritten b info).Contains head.mem out.mem ∧
      Nonempty (InnerObservations head out iteration obs) := by
  obtain ⟨header, headerObs, headerRun, headerCount, headerPC, headerSP, headerLive, headerRegs,
    headerOffset, headerBytes, tag, headerFrame, headerTrace⟩ := c.prepare_header room grants loaded inv more
  obtain ⟨padStart, addressObs, addressRun, addressCount, addressPC, addressSP, addressLive, addressRegs,
    padPtr, keyPtr, previous, addressFrame, addressTrace⟩ :=
    c.setup_addresses room (grants.trans headerRun.entry_grants) (headerRun.keeps_code loaded) headerPC headerSP headerLive headerRegs
      ((headerRegs ⟨2, by decide⟩).trans inv.parameters.scratch)
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have previousCount : (if iteration = 0 then 0 else 32) ≤ 32 := by split <;> decide
  have setup : MemoryFrame (iterationSetup b info iteration) head.mem padStart.mem :=
    (headerFrame.append addressFrame).widen (fun _ h => h.elim (fun a => a.elim Or.inl (Or.inr ∘ Or.inl))
      (Or.inr ∘ Or.inr))
  have insideWrite (p : Addr) : (expandScratchWritten b info).Contains p → b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by omega) p
  have setupStack (p : Addr) (on : b.stack.Contains p) : ¬ iterationSetup b info iteration p :=
    fun hit => c.valid.stackScratch p ⟨on, insideWrite p (c.setup_subset room iteration p hit)⟩
  have headerStack (p : Addr) (on : b.stack.Contains p) :
      ¬ ((iterationHeader b).Contains p ∨ (iterationCounter b info).Contains p) :=
    fun h => setupStack p on (h.elim Or.inl (Or.inr ∘ Or.inl))
  have size : padStart.mem.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8) := by
    have r := setup.read_word (regionSlice b.scratch 8 8)
      (regionSlice_valid _ _ _ c.valid.scratch (by omega)) (c.setup_keeps_size room iteration) 0
      (by change 8 ≤ 8; decide)
    simp only [regionSlice, BitVec.add_zero] at r
    exact r.trans inv.innerSize
  have keyAt (i : Fin 64) :
      padStart.mem.read8 (localStack s + 96#64 + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec := by
    apply Eq.trans (setup.read8 (setupStack _ ?_)) (inv.keyAt i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.local_contains _ (by have := i.isLt; omega)
  have prevAt (i : Fin (Hkdf.block prk.bytes info.bytes iteration).size) :
      padStart.mem.read8 (b.scratch.base + 96#64 + BitVec.ofNat 64 i.val) =
        (Hkdf.block prk.bytes info.bytes iteration)[i.val]!.toBitVec := by
    refine (previous i).trans ((headerFrame.read8 (headerStack _ ?_)).trans (inv.previousAt i))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have lt : i.val < (if iteration = 0 then 0 else 32) :=
      (previous_size prk.bytes info.bytes iteration) ▸ i.isLt
    split at lt <;> exact c.local_contains _ (by omega)
  have stableHeader (off : Nat) (fits : off + 8 ≤ 32) :
      padStart.mem.read64 (b.scratch.base + BitVec.ofNat 64 off) =
        header.mem.read64 (b.scratch.base + BitVec.ofNat 64 off) := by
    have r := addressFrame.read_word (regionSlice b.scratch off 8)
      (regionSlice_valid _ _ _ c.valid.scratch (by omega))
      (fun p on other => regionSlices_disjoint _ off 8 96 _ c.valid.scratch
        (by omega) (by omega) p ⟨on, other⟩) 0 (by change 8 ≤ 8; decide)
    simpa only [regionSlice, BitVec.add_zero] using r
  have tagAt : padStart.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 info.bytes.size) =
      (UInt8.ofNat (iteration + 1)).toBitVec := by
    refine (addressFrame.read8 ?_).trans tag
    intro on
    have one : (iterationCounter b info).Contains (b.scratch.base + 128#64 + BitVec.ofNat 64 info.bytes.size) := by
      have h := caller_region_contains_offset (iterationCounter b info)
        (regionSlice_valid _ _ _ c.valid.scratch (by omega)) 0 (by change 0 < 1; decide)
      simpa only [iterationCounter, regionSlice, BitVec.add_zero, BitVec.ofNat_add, BitVec.add_assoc] using h
    exact regionSlices_disjoint _ 96 _ (128 + info.bytes.size) 1 c.valid.scratch (by omega) (by omega) _ ⟨on, one⟩
  have infoAt (i : Fin info.bytes.size) :
      padStart.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) = info.bytes[i.val]!.toBitVec :=
    (setup.read8 (c.setup_keeps_info room iteration i)).trans (inv.infoAt i)
  have padArgs : PadArguments base b s padStart prk info length iteration :=
    ⟨addressPC, addressSP, addressLive, padPtr, keyPtr, (addressRegs ⟨9, by decide⟩).trans inv.ipad,
      (addressRegs ⟨2, by decide⟩).trans inv.parameters.scratch, keyAt, size,
      (stableHeader 16 (by decide)).trans headerOffset, (stableHeader 24 (by decide)).trans headerBytes,
      prevAt, infoAt, tagAt⟩
  obtain ⟨out, padObs, padRun, padCount, outPC, outSP, outLive, padRegs, encoded, padFrame, padShape, padEffect⟩ :=
    c.write_pad room (grants.trans (headerRun.append addressRun).entry_grants) ((headerRun.append addressRun).keeps_code loaded) padArgs
  let start := if iteration = 0 then 64 else 32
  have startRange : 32 ≤ start ∧ start ≤ 64 := by dsimp [start]; split <;> decide
  have padSubset (p : Addr) :
      (regionSlice b.scratch start 64).Contains p → (expandScratchWritten b info).Contains p :=
    regionSlice_subset _ start 64 8 (121 + info.bytes.size) c.valid.scratch (by omega) (by omega) (by omega) p
  refine ⟨out, _, (headerRun.append addressRun).append padRun, ?_, outPC, outSP, outLive, addressRegs.trans padRegs,
    encoded, ?_, ?_, (setup.append padFrame).widen (fun p h => h.elim (c.setup_subset room iteration p) (padSubset p)),
    ⟨⟨header, padStart, headerObs, addressObs, headerTrace, addressTrace, headerSP.trans inv.sp.symm,
      ?_, headerLive, headerRegs, addressSP.trans inv.sp.symm, ?_, addressLive, ?_, ?_, padEffect, ?_⟩⟩⟩
  rotate_left 3
  · rw [headerPC, inv.pc, BitVec.add_assoc]
    split <;> rfl
  · rw [addressPC, inv.pc, BitVec.add_assoc]
    rfl
  · have headerPtr : header.readReg64 .x21 = b.scratch.base :=
      (headerRegs ⟨2, by decide⟩).trans inv.parameters.scratch
    rw [padPtr, headerPtr]
    unfold iterationPad
    split <;> rfl
  · rw [keyPtr, inv.sp]
  · rw [padShape]
  · rw [List.length_append, List.length_append, headerCount, padCount]
    omega
  · intro i
    refine (padFrame.read8 ?_).trans (infoAt i)
    intro on
    have point : (regionSlice b.scratch 128 info.bytes.size).Contains
        (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) :=
      caller_region_contains_offset _ (regionSlice_valid _ _ _ c.valid.scratch (by omega)) _ i.isLt
    exact regionSlices_disjoint _ start 64 128 info.bytes.size c.valid.scratch (by omega) (by omega) _ ⟨on, point⟩
  · have r := padFrame.read_word (regionSlice b.scratch 8 8)
      (regionSlice_valid _ _ _ c.valid.scratch (by omega))
      (fun p on other => regionSlices_disjoint _ 8 8 start 64 c.valid.scratch (by omega) (by omega) p ⟨on, other⟩)
      0 (by change 8 ≤ 8; decide)
    simp only [regionSlice, BitVec.add_zero] at r
    exact r.trans size

private theorem ExpandCall.inner_format {base s b prk info length head events iteration}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base s events head) (inv : LoopInvariant base b s head prk info length iteration)
    (more : iteration < hkdfBlockCount length) :
    ∃ out obs, LinkedExecution base head obs out ∧ obs.length ≤ 32 ∧
      out.pc = routineAddress base expand + 0x180#64 ∧ out.sp = localStack s ∧
      out.status = .Running ∧ LoopRegisters head out ∧
      EncodedByteList out.mem (b.scratch.base + 8#64) (hkdfBlockInner prk info iteration b.scratch.bytes) ∧
      (∀ i : Fin info.bytes.size, out.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
        info.bytes[i.val]!.toBitVec) ∧
      out.mem.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8) ∧
      MemoryFrame (expandScratchWritten b info).Contains head.mem out.mem ∧
      Nonempty (InnerObservations head out iteration obs) := by
  obtain ⟨out, obs, ran, result⟩ :=
    c.localMemory.inner_format room prior.grants (prior.keeps_code _ c.executable) inv more
  exact ⟨out, obs, ran.to_linked (by simp [localBodies]), result⟩

structure BlockObservations (base : Addr) (b : ExpandBuffers) (s head : Arm64.State) (prk info : ByteList)
    (length iteration : Nat) (events : List InstructionObservation) where
  message : Arm64.State
  ready : Arm64.State
  bodyOut : Arm64.State
  messageEvents : List InstructionObservation
  outputEvents : List InstructionObservation
  inputTrace : InnerObservations head message iteration messageEvents
  messagePC : message.pc = routineAddress base expand + 0x180#64
  messageSP : message.sp = localStack s
  messageLive : message.status = .Running
  messageRegs : LoopRegisters head message
  hmacTrace : FinishBody base (enteredState (finishArguments base message) 224#64) bodyOut
    (hkdfBlockInner prk info iteration b.scratch.bytes) (hmacKey prk)
  digest : DigestReady base b s head ready prk info length iteration
  copyTrace : OutputObservations base b s ready length iteration outputEvents
  shape : events = (messageEvents ++ (rangeEvents expand 0x180 4 message ++ hmacTrace.nativeTrace)) ++ outputEvents

theorem ExpandCall.expand_block {base s b prk info length head events iteration}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base s events head) (inv : LoopInvariant base b s head prk info length iteration)
    (more : iteration < hkdfBlockCount length) :
    ∃ out obs, LinkedExecution base head obs out ∧
      obs.length ≤ 116 + finishStepBound (hkdfBlockInner prk info iteration b.scratch.bytes).bytes.size ∧
      LoopInvariant base b s out prk info length (iteration + 1) ∧
      Nonempty (BlockObservations base b s head prk info length iteration obs) := by
  obtain ⟨message, msgObs, msgRun, msgCount, msgPC, msgSP, msgLive, msgRegs, encoded, infoKept, innerSize, msgFrame, ⟨msgTrace⟩⟩ :=
    c.inner_format room prior inv more
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have scratchInside (p : Addr) : (expandScratchWritten b info).Contains p → b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by omega) p
  have avoidsScratch (p : Addr) (on : b.stack.Contains p) : ¬ (expandScratchWritten b info).Contains p :=
    fun hit => c.valid.stackScratch p ⟨on, scratchInside p hit⟩
  have keyKept (i : Fin 64) :
      message.mem.read8 (localStack s + 96#64 + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec := by
    refine (msgFrame.read8 (avoidsScratch _ ?_)).trans (inv.keyAt i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.local_contains _ (by have := i.isLt; omega)
  obtain ⟨ready, digestObs, digestRun, digestCount, readyPC, readySP, readyLive, readyRegs, digest, digestFrame, bodyOut, body, shape⟩ :=
    c.finish_block room (prior.append msgRun) iteration msgPC msgSP msgLive
      ((msgRegs ⟨2, by decide⟩).trans inv.parameters.scratch) keyKept encoded
  have finishInside (p : Addr) :
      (regionSlice b.stack 0 640).Contains p ∨ (regionSlice b.stack 800 32).Contains p → b.stack.Contains p :=
    fun h => h.elim (c.stack_slice_inside 0 640 (by decide) p) (c.stack_slice_inside 800 32 (by decide) p)
  have finishScratch (p : Addr) (on : b.scratch.Contains p) :
      ¬ ((regionSlice b.stack 0 640).Contains p ∨ (regionSlice b.stack 800 32).Contains p) :=
    fun h => c.valid.stackScratch p ⟨finishInside p h, on⟩
  have stackCut (off extent : Nat) (lo : 640 ≤ off) (hi : off + extent ≤ 800) (p : Addr)
      (on : (regionSlice b.stack off extent).Contains p) :
      ¬ ((regionSlice b.stack 0 640).Contains p ∨ (regionSlice b.stack 800 32).Contains p) := by
    have size := c.stack_bytes
    intro h
    rcases h with left | right
    · exact regionSlices_disjoint _ 0 640 off extent c.valid.stack (by omega) (by omega) p ⟨left, on⟩
    · exact regionSlices_disjoint _ off extent 800 32 c.valid.stack hi (by omega) p ⟨on, right⟩
  have d : DigestReady base b s head ready prk info length iteration := by
    refine ⟨readyPC, readySP, readyLive, inv, msgRegs.trans readyRegs, ?_, ?_, digest, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine (digestFrame.read8 (finishScratch _ ?_)).trans (infoKept i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.valid.scratch _ (by have := i.isLt; omega)
    · intro i
      refine (digestFrame.read8 (stackCut 736 64 (by decide) (by decide) _ ?_)).trans (keyKept i)
      have valid := regionSlice_valid b.stack 736 64 c.valid.stack (by rw [c.stack_bytes]; decide)
      have cell := caller_region_contains_offset _ valid i.val i.isLt
      have target : (regionSlice b.stack 736 64).base + BitVec.ofNat 64 i.val =
          localStack s + 96#64 + BitVec.ofNat 64 i.val :=
        congrArg (· + BitVec.ofNat 64 i.val) (congrArg Region.base (c.local_region 96 64))
      rwa [← target]
    · exact (digestFrame.read_word b.scratch c.valid.scratch finishScratch 8 (by omega)).trans innerSize
    · intro p on
      exact (digestFrame p (fun h => c.valid.stackOutput p ⟨finishInside p h, on⟩)).trans
        (msgFrame p (fun h => c.valid.scratchOutput p ⟨scratchInside p h, on⟩))
    · intro p on
      have region : regionSlice b.stack 640 96 = savedFrame s := by
        rw [c.local_region 0 96]
        simp [savedFrame]
      exact (digestFrame p (stackCut 640 96 (by decide) (by decide) _ (region.symm ▸ on))).trans
        ((msgFrame p (avoidsScratch p (c.saved_inside p on))).trans (inv.spills p on))
    · intro p stack scratch output
      exact (digestFrame p (fun hit => stack (finishInside p hit))).trans
        ((msgFrame p scratch).trans (inv.frame p stack scratch output))
    · have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
      have span : 8 + (b.scratch.bytes - 8) ≤ b.scratch.bytes := by omega
      apply encoded.preserved (hkdfBlockInner_layout _ _ _ _ room.scratch) (le_refl _)
        (regionSlice_valid _ _ _ c.valid.scratch span)
      intro p hit
      exact digestFrame p (finishScratch p (regionSlice_inside _ _ _ c.valid.scratch span p hit))
  obtain ⟨out, outObs, outRun, outCount, next, ⟨copyTrace⟩⟩ :=
    c.copy_output room ((prior.append msgRun).append digestRun) d more
  refine ⟨out, _, (msgRun.append digestRun).append outRun, ?_, next,
    ⟨⟨message, ready, bodyOut, msgObs, outObs, msgTrace, msgPC, msgSP, msgLive, msgRegs,
      body, d, copyTrace, ?_⟩⟩⟩
  rotate_left
  · rw [shape]
  rw [List.length_append, List.length_append]
  omega

end Crypto.HKDFSHA256.ARM64
