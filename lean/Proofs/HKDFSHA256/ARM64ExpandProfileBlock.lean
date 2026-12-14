import Proofs.HKDFSHA256.ARM64ExpandBlock
import Proofs.HKDFSHA256.ARM64ExpandProfileFinish

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

structure ProfileBlockObservations (fast : Bool) (os : Crypto.HMACSHA256.KeyProfile.System) (base : Addr)
    (b : ExpandBuffers) (s : Arm64.State) (head : State) (prk info : ByteList)
    (length iteration : Nat) (trace : List InstructionObservation) where
  message : Arm64.State
  digestState : State
  finishBodyOut : State
  inputEvents : List InstructionObservation
  outputEvents : List InstructionObservation
  messageTrace : InnerObservations head.cpu message iteration inputEvents
  messagePC : message.pc = routineAddress base expand + 0x180#64
  messageSP : message.sp = localStack s
  messageLive : message.status = .Running
  messageRegs : LoopRegisters head.cpu message
  hmac : ProfileFinishBody fast os (expandProfileFinishBase base)
    ⟨enteredState (finishArguments base message) 224#64, head.fpcr⟩ finishBodyOut
    (hkdfBlockInner prk info iteration b.scratch.bytes) (hmacKey prk)
  digest : DigestReady base b s head.cpu digestState.cpu prk info length iteration
  copy : OutputObservations base b s digestState.cpu length iteration outputEvents
  shape : trace = (inputEvents ++ (rangeEvents expand 0x180 4 message ++
    ProfileFinishBody.trace (s := ⟨finishArguments base message, head.fpcr⟩) hmac)) ++ outputEvents

theorem ProfileExpandCaller.expand_block {fast os base s b prk info length authority iteration}
    (c : ProfileExpandCaller fast os base s b prk info length authority)
    (room : ExpandRoom b info length) (head : State)
    (prior : GrantsPreserved s.mem head.cpu.mem) (images : ExpandImages fast os base head.cpu.mem)
    (inv : LoopInvariant base b s head.cpu prk info length iteration) (more : iteration < hkdfBlockCount length) :
    ∃ out obs, ProfileExpandPath fast os base authority (expandBorrowScope fast os base b) head obs out ∧ ExpandImages fast os base out.cpu.mem ∧
      LoopInvariant base b s out.cpu prk info length (iteration + 1) ∧
      Nonempty (ProfileBlockObservations fast os base b s head prk info length iteration obs) := by
  obtain ⟨message, msgObs, msgRun, _, msgPC, msgSP, msgLive, msgRegs, encoded, infoKept, innerSize, msgFrame, ⟨msgTrace⟩⟩ :=
    c.localMemory.inner_format room prior images.wrapper inv more
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have scratchInside (p : Addr) : (expandScratchWritten b info).Contains p → b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by omega) p
  have avoidsScratch (p : Addr) (on : b.stack.Contains p) : ¬ (expandScratchWritten b info).Contains p :=
    fun hit => c.valid.stackScratch p ⟨on, scratchInside p hit⟩
  have keyKept (i : Fin 64) :
      message.mem.read8 (localStack s + 96#64 + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec := by
    refine (msgFrame.read8 (avoidsScratch _ ?_)).trans (inv.keyAt i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.localMemory.local_contains _ (by have := i.isLt; omega)
  obtain ⟨ready, digestObs, digestRun, digestImages, readyPC, readySP, readyLive, readyRegs, digest, digestFrame, bodyOut, body, shape⟩ :=
    c.finish_block room ⟨message, head.fpcr⟩ (prior.trans msgRun.entry_grants) (images.localSteps msgRun)
      iteration msgPC msgSP msgLive
      ((msgRegs ⟨2, by decide⟩).trans inv.parameters.scratch) keyKept encoded
  have finishInside (p : Addr) :
      (regionSlice b.stack 0 (expandLower fast)).Contains p ∨ (regionSlice b.stack (expandLower fast + 160) 32).Contains p → b.stack.Contains p :=
    by
      have bytes := c.stackBytes
      unfold expandFrameBytes at bytes
      rintro (work | mac)
      · exact regionSlice_inside _ _ _ c.valid.stack (by omega) p work
      · exact regionSlice_inside _ _ _ c.valid.stack (by omega) p mac
  have finishScratch (p : Addr) (on : b.scratch.Contains p) :
      ¬ ((regionSlice b.stack 0 (expandLower fast)).Contains p ∨ (regionSlice b.stack (expandLower fast + 160) 32).Contains p) :=
    fun h => c.valid.stackScratch p ⟨finishInside p h, on⟩
  have stackCut (off extent : Nat) (lo : (expandLower fast) ≤ off) (hi : off + extent ≤ (expandLower fast + 160)) (p : Addr)
      (on : (regionSlice b.stack off extent).Contains p) :
      ¬ ((regionSlice b.stack 0 (expandLower fast)).Contains p ∨ (regionSlice b.stack (expandLower fast + 160) 32).Contains p) := by
    have size := c.stackBytes
    unfold expandFrameBytes at size
    intro h
    rcases h with left | right
    · exact regionSlices_disjoint _ 0 (expandLower fast) off extent c.valid.stack (by omega) (by omega) p ⟨left, on⟩
    · exact regionSlices_disjoint _ off extent (expandLower fast + 160) 32 c.valid.stack hi (by omega) p ⟨on, right⟩
  have d : DigestReady base b s head.cpu ready.cpu prk info length iteration := by
    refine ⟨readyPC, readySP, readyLive, inv, msgRegs.trans readyRegs, ?_, ?_, digest, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine (digestFrame.read8 (finishScratch _ ?_)).trans (infoKept i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.valid.scratch _ (by have := i.isLt; omega)
    · intro i
      refine (digestFrame.read8 (stackCut (expandLower fast + 96) 64 (by omega) (by omega) _ ?_)).trans (keyKept i)
      have valid := regionSlice_valid b.stack (expandLower fast + 96) 64 c.valid.stack (by rw [c.stackBytes]; unfold expandFrameBytes; omega)
      have cell := caller_region_contains_offset _ valid i.val i.isLt
      have target : (regionSlice b.stack (expandLower fast + 96) 64).base + BitVec.ofNat 64 i.val =
          localStack s + 96#64 + BitVec.ofNat 64 i.val :=
        congrArg (· + BitVec.ofNat 64 i.val) (congrArg Region.base (c.localSlice 96 64))
      rwa [← target]
    · exact (digestFrame.read_word b.scratch c.valid.scratch finishScratch 8 (by omega)).trans innerSize
    · intro p on
      exact (digestFrame p (fun h => c.valid.stackOutput p ⟨finishInside p h, on⟩)).trans
        (msgFrame p (fun h => c.valid.scratchOutput p ⟨scratchInside p h, on⟩))
    · intro p on
      have region : regionSlice b.stack (expandLower fast) 96 = savedFrame s := by
        exact c.savedSlice.symm
      exact (digestFrame p (stackCut (expandLower fast) 96 (by omega) (by omega) _ (region.symm ▸ on))).trans
        ((msgFrame p (avoidsScratch p (c.savedInside p on))).trans (inv.spills p on))
    · intro p stack scratch output
      exact (digestFrame p (fun hit => stack (finishInside p hit))).trans
        ((msgFrame p scratch).trans (inv.frame p stack scratch output))
    · have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
      have span : 8 + (b.scratch.bytes - 8) ≤ b.scratch.bytes := by omega
      apply encoded.preserved (hkdfBlockInner_layout _ _ _ _ room.scratch) (le_refl _)
        (regionSlice_valid _ _ _ c.valid.scratch span)
      intro p hit
      exact digestFrame p (finishScratch p (regionSlice_inside _ _ _ c.valid.scratch span p hit))
  obtain ⟨out, outObs, outRun, _, next, ⟨copyTrace⟩⟩ :=
    c.localMemory.copy_output room ((prior.trans msgRun.entry_grants).trans digestRun.grants)
      digestImages.wrapper d more
  refine ⟨⟨out, ready.fpcr⟩, _, ((ProfileExpandPath.localSteps msgRun images.wrapper).append digestRun).append (.localSteps outRun digestImages.wrapper),
    digestImages.localSteps outRun, next, ⟨⟨message, ready, bodyOut, msgObs, outObs, msgTrace, msgPC, msgSP,
    msgLive, msgRegs, body, d, copyTrace, ?_⟩⟩⟩
  rw [shape]

end Crypto.HKDFSHA256.ARM64
