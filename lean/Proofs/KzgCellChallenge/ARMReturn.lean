import Proofs.KzgCellChallenge.ARMFrEntry
import Proofs.KzgFrInverse.ARMRestoration

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_word savedRegister read64_eq_of_cells restoreCode)
open Crypto.Kzg.FrInverse.ARM64 (Restoration)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open Crypto.Kzg.Challenge.ARM64.Digest (Execution execute result_bytes result_control)

structure BeforeReturn {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed : State} {head hashEvents : List InstructionObservation}
    (h : HashPath c transcript hashed head hashEvents)
    (out : State) (wrapper callee : List InstructionObservation) : Prop where
  wrapperPath : LinkedExecution (text image base) hashed wrapper (frEntry image base hashed)
  wrapperTrace : wrapper = callEvents .digest image hashed
  calleePath : LinkedExecution (text image base) (frEntry image base hashed) callee out
  digestRun : Execution (fr_entry_ready c h) callee out
  result : Crypto.Kzg.FrFromDigest.ARM64.encode
    (Crypto.P256.ModAdd.ARM64.readLimbs out.mem (c.cpu.readReg64 .x0)) =
    referenceBytes c.args.commitments c.args.entries
  returned : out.pc = base + 320#64
  live : out.status = .Running

set_option maxRecDepth 8192 in
theorem wrapper_runs_digest {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed : State} {head hashEvents : List InstructionObservation}
    (h : HashPath c transcript hashed head hashEvents) :
    ∃ out wrapper callee, BeforeReturn h out wrapper callee := by
  have before := h.wrapper_and_sha.keeps_code (c.load .wrapper)
  obtain ⟨setup, invoked, measured⟩ := wrapper_call .digest hashed h.exitPC before h.call.running
  obtain ⟨operations, final, ran⟩ := execute (fr_entry_ready c h)
  have output := result_bytes ran
  have control := result_control ran
  have p := h.digest_arguments
  refine ⟨final, setup, operations, invoked, measured, digest_in_linked_image image base ran.path, ran, ?_,
    control.1, control.2.1⟩
  change Crypto.Kzg.FrFromDigest.ARM64.encode
      (Crypto.P256.ModAdd.ARM64.readLimbs final.mem ((frEntry image base hashed).readReg64 .x1)) =
    Crypto.Kzg.FrFromDigest.referenceBytes (Crypto.Kzg.FrFromDigest.digestAt
      hashed.mem ((frEntry image base hashed).readReg64 .x0)) at output
  rw [show (frEntry image base hashed).readReg64 .x1 = _ from p.1,
    show (frEntry image base hashed).readReg64 .x0 = _ from p.2.1, h.value] at output
  exact output.trans (digest_call_result c.args.commitments c.args.entries c.geometry.shaLength)

set_option maxRecDepth 8192 in
theorem prepared_frame {image : Image} {base : Word} (c : Invocation image base) (p : Word)
    (outside : ¬(c.args.work (c.cpu.readReg64 .x2)).Contains p) :
    (runDecoded prepare c.cpu).mem.cells p = (frameMem c.cpu 96#64).cells p := by
  have ready : WorkspaceStart c (runDecoded prepare c.cpu) := prep_serial c
  have valid := work_valid c
  have extent := caller_outside_delta _ valid p outside
  change workExtent c.args.commitments.size c.args.entries.size ≤ (p - c.cpu.readReg64 .x2).toNat at extent
  unfold workExtent inputExtent at extent
  rw [ready.memory]
  refine (writeWords_outside _ _ _ _ _ ?_).trans (writeWords_outside _ _ _ _ _ ?_)
  · rw [Crypto.HMACSHA256.copy_offset_distance p (c.cpu.readReg64 .x2) 24 (by omega)]
    omega
  · change 24 ≤ (p - c.cpu.readReg64 .x2).toNat
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem restoration_ready {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed before : State} {head hashEvents wrapper body : List InstructionObservation}
    {h : HashPath c transcript hashed head hashEvents}
    (run : BeforeReturn h before wrapper body) :
    Restoration c.cpu before := by
  let orig := c.cpu
  let work := c.args.work (orig.readReg64 .x2)
  let frameAll := frame orig
  let saved := regionSlice frameAll 416 96
  let hashedStack := callerStack (CallSite.hash.entry image base transcript)
  let hashDst := callerOutput (CallSite.hash.entry image base transcript)
  let f := frEntry image base hashed
  have frameMem : frameAll ∈ exclusive c.args (orig.readReg64 .x0) (orig.readReg64 .x2) frameAll := by simp [exclusive]
  have valid : frameAll.Valid := c.geometry.valid _ (List.mem_append_right _ frameMem)
  have w : work.Valid := work_valid c
  have workAway : frameAll.Disjoint work := fun p hit => c.geometry.workStack p hit.symm
  have resultAway : frameAll.Disjoint ⟨orig.readReg64 .x0, 32⟩ := fun p hit => c.geometry.resultStack p hit.symm
  have slotBase : saved.base = orig.sp - 96#64 :=
    congrArg Region.base (Crypto.HMACSHA256.stackRegion_slice orig.sp 512 416 96 (by decide))
  have slot (i : Nat) (inside : i < 96) : saved.Contains (orig.sp - 96#64 + BitVec.ofNat 64 i) := by
    rw [← slotBase]
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ valid (by change _ ≤ 512; decide)) _ inside
  have childOut : Crypto.Kzg.FrFromDigest.ARM64.outputRegion f = ⟨orig.readReg64 .x0, 32⟩ :=
    congrArg (fun p : Word => (⟨p, 32⟩ : Region)) h.digest_arguments.1
  have disposition : before.sp = orig.sp - 96#64 :=
    (result_control run.digestRun).2.2.stack.trans h.digest_arguments.2.2.1
  have all := (h.wrapper_and_sha.append run.wrapperPath).append run.calleePath
  have noHashFrame : hashedStack.Disjoint saved := by
    rw [show hashedStack = regionSlice frameAll 0 416 from hash_stack h.ready]
    exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 512; decide)
  have noFrFrame : (Crypto.Kzg.FrFromDigest.ARM64.stackRegion f).Disjoint saved := by
    rw [fr_stack h]
    exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 512; decide)
  have savedCell (p : Word) (hi : saved.Contains p) : before.mem.cells p =
      (Crypto.HMACSHA256.ARM64.frameMem orig 96#64).cells p := by
    have callerCell := regionSlice_inside _ _ _ valid (by change _ ≤ 512; decide) p hi
    have awayWork : ¬work.Contains p := fun hit => workAway p ⟨callerCell, hit⟩
    have awayOut : ¬(⟨orig.readReg64 .x0, 32⟩ : Region).Contains p := fun hit => resultAway p ⟨callerCell, hit⟩
    have awayHashDst : ¬hashDst.Contains p := by
      rw [show hashDst = c.args.digest (orig.readReg64 .x2) from hash_output h.ready]
      exact fun hit => awayWork (digest_inside w p hit)
    have hashCorner : hashedStack.Valid := h.call.caller.elim fun _ entry => entry.stackValid
    have writes := h.call.frame p
      (caller_outside_delta hashedStack hashCorner p (fun hit => noHashFrame p ⟨hit, hi⟩))
      (caller_outside_delta hashDst
        (by rw [show hashDst = c.args.digest (orig.readReg64 .x2) from hash_output h.ready]
            exact digest_valid w) p awayHashDst)
    have childFrame := run.digestRun.frame p
      (fun hit => hit.elim (fun writes => noFrFrame p ⟨writes, hi⟩)
        (fun writes => awayOut (childOut ▸ writes)))
    have outsideComm : ¬(allCommitments c).Contains p := fun hit =>
      awayWork (regionSlice_inside work 72 (48 * c.args.commitments.size) w
        (by change _ ≤ workExtent _ _; unfold workExtent inputExtent; omega) p hit)
    have outsideRecords : ¬(allRecords c).Contains p := fun hit =>
      awayWork (regionSlice_inside work (recordOffset c.args 0) (2112 * c.args.entries.size) w
        (by change _ ≤ workExtent _ _; unfold workExtent inputExtent recordOffset; omega) p hit)
    exact childFrame.trans (writes.trans ((h.ready.frame p outsideComm outsideRecords).trans
      (prepared_frame c p awayWork)))
  have alignment : (orig.sp - 96#64).toNat % 16 = 0 :=
    Crypto.HMACSHA256.stackRegion_aligned orig.sp 96 c.stackAligned (by decide)
      (Nat.le_trans (by decide : 96 ≤ 512) c.stackAvailable)
  refine ⟨disposition, ?_, ?_, ?_⟩
  · simp [Arm64.State.spAligned, disposition, mode_mask _ alignment]
  · intro i
    rw [disposition]
    apply linked_readable all
    apply caller_read_of_bytes
    intro j within
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have cell := slot (8 * i.val + j) (by have := i.isLt; omega)
    exact c.readable _ (.inr ⟨frameAll, frameMem,
      regionSlice_inside _ _ _ valid (by change _ ≤ 512; decide) _ cell⟩)
  · intro i
    rw [disposition]
    have cells : before.mem.read64 (orig.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        (Crypto.HMACSHA256.ARM64.frameMem orig 96#64).read64 (orig.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact savedCell _ (slot _ (by have := i.isLt; have := j.isLt; omega))
    rw [cells]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)

end Crypto.Kzg.CellChallenge.ARM64
