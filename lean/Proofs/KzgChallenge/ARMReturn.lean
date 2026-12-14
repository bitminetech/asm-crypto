import Proofs.KzgChallenge.ARMFrEntry
import Proofs.KzgFrInverse.ARMRestoration

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_word savedRegister read64_eq_of_cells)
open Crypto.Kzg.FrInverse.ARM64 (Restoration restore_effect)

def beforeDigest (image : Image) (s : State) : List InstructionObservation :=
  Crypto.HMACSHA256.ARM64.decodedEvents Fragment.digestArgs.instructions s ++ [
    instructionObservation (CallSite.digest.instruction image) (argumentState s .x19)]

structure BeforeReturn {image : Image} {base : Word} {c : Invocation image base}
    {outBlob hashed : State} {head hashEvents : List InstructionObservation}
    (h : HashPath c outBlob hashed head hashEvents)
    (out : State) (wrapper callee : List InstructionObservation) : Prop where
  wrapperPath : LinkedExecution (text image base) hashed wrapper (frEntry image base hashed)
  wrapperLength : wrapper.length = 4
  wrapperTrace : wrapper = beforeDigest image hashed
  calleePath : LinkedExecution (text image base) (frEntry image base hashed) callee out
  digestRun : Digest.Execution (fr_entry_ready c h) callee out
  result : Crypto.Kzg.FrFromDigest.ARM64.encode
    (Crypto.P256.ModAdd.ARM64.readLimbs out.mem (resultRegion c.cpu).base) = referenceBytes c.blob c.commitment
  returned : out.pc = base + 196#64
  live : out.status = .Running

theorem digest_base {image : Image} {base : Word} {c : Invocation image base}
    {outBlob hashed : State} {head hashEvents : List InstructionObservation}
    (h : HashPath c outBlob hashed head hashEvents) :
    hashed.pc = base + 180#64 :=
  h.result.returnAddress.trans (hash_entry_regs c outBlob h.copy).2.2.2.2.2.1

set_option maxHeartbeats 6000000 in
theorem wrapper_runs_digest {image : Image} {base : Word} {c : Invocation image base}
    {outBlob hashed : State} {head hashEvents : List InstructionObservation}
    (h : HashPath c outBlob hashed head hashEvents) :
    ∃ out wrapper callee, BeforeReturn h out wrapper callee := by
  have history := h.prepare.append h.hash
  have before := history.keeps_code (c.load .wrapper)
  let setup := Crypto.HMACSHA256.ARM64.decodedEvents Fragment.digestArgs.instructions hashed
  have size : setup.length = 3 := by
    simp only [setup, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  have establish := fragment_observed image base .digestArgs hashed (digest_base h) before
    ((congrArg State.status (argument_effect hashed .x19 (.inr rfl))).trans h.result.running)
  change LinkedExecution (text image base) hashed setup (runDecoded (callArguments .x19) hashed) at establish
  rw [argument_effect hashed .x19 (.inr rfl)] at establish
  let s := argumentState hashed .x19
  have atCall : s.pc = base + 192#64 := by
    change hashed.pc + 12#64 = _
    rw [digest_base h, BitVec.add_assoc]
    rfl
  have callRun := call_fetched image base .digest s atCall
    (establish.keeps_code before) h.result.running
  have toCallee : LinkedExecution (text image base) hashed
      (setup ++ [instructionObservation (CallSite.digest.instruction image) s])
      (frEntry image base hashed) := establish.append callRun
  obtain ⟨operations, final, ran⟩ := Digest.execute (fr_entry_ready c h)
  have output := Digest.result_bytes ran
  have control := Digest.result_control ran
  have p := fr_entry_regs h
  refine ⟨final, _, operations, toCallee, ?_, rfl, digest_in_linked_image image base ran.path, ran, ?_,
    control.1, control.2.1⟩
  · rw [List.length_append, List.length_singleton, size]
  · change Crypto.Kzg.FrFromDigest.ARM64.encode
      (Crypto.P256.ModAdd.ARM64.readLimbs final.mem ((frEntry image base hashed).readReg64 .x1)) =
    Crypto.Kzg.FrFromDigest.referenceBytes (Crypto.Kzg.FrFromDigest.digestAt
      hashed.mem ((frEntry image base hashed).readReg64 .x0)) at output
    rw [p.1, p.2.1, h.digest, digest_call_result] at output
    exact output

set_option maxHeartbeats 6000000 in
theorem restoration_ready {image : Image} {base : Word} {c : Invocation image base}
    {outBlob hashed before : State} {head hashEvents wrapper body : List InstructionObservation}
    {h : HashPath c outBlob hashed head hashEvents}
    (run : BeforeReturn h before wrapper body) :
    Restoration c.cpu before := by
  let orig := c.cpu
  let frameAll := frame orig
  let saved := regionSlice frameAll 416 96
  let hashedStack := callerStack (hashEntry image base outBlob)
  let hashDst := callerOutput (hashEntry image base outBlob)
  let d := address image base .digest
  let f := frEntry image base hashed
  have valid : frameAll.Valid := c.exclusive_valid (by simp [frameAll, orig, exclusiveRegions])
  have w : (workRegion orig).Valid := c.exclusive_valid (by simp [orig, exclusiveRegions])
  have workAway : frameAll.Disjoint (workRegion orig) := c.frameWork
  have resultAway : frameAll.Disjoint (resultRegion orig) := c.frameResult
  have slotBase : saved.base = orig.sp - 96#64 :=
    congrArg Region.base (Crypto.HMACSHA256.stackRegion_slice orig.sp 512 416 96 (by decide))
  have slot (i : Nat) (inside : i < 96) : saved.Contains (orig.sp - 96#64 + BitVec.ofNat 64 i) := by
    rw [← slotBase]
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ valid (by change _ ≤ 512; decide)) _ inside
  have childOut : Crypto.Kzg.FrFromDigest.ARM64.outputRegion f = resultRegion orig :=
    congrArg (fun p : Word => (⟨p, 32⟩ : Region)) (fr_entry_regs h).1
  have disposition : before.sp = orig.sp - 96#64 :=
    (Digest.result_control run.digestRun).2.2.stack.trans (fr_entry_regs h).2.2.1
  have all := ((h.prepare.append h.hash).append run.wrapperPath).append run.calleePath
  have noHashFrame : hashedStack.Disjoint saved := by
    rw [show hashedStack = regionSlice frameAll 0 416 from child_stack c outBlob h.copy]
    exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 512; decide)
  have noFrFrame : (Crypto.Kzg.FrFromDigest.ARM64.stackRegion f).Disjoint saved := by
    rw [fr_stack h]
    exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 512; decide)
  have savedCell (p : Word) (hi : saved.Contains p) : before.mem.cells p = (frameMem orig 96#64).cells p := by
    have callerCell := regionSlice_inside _ _ _ valid (by change _ ≤ 512; decide) p hi
    have awayWork : ¬(workRegion orig).Contains p := fun hit => workAway p ⟨callerCell, hit⟩
    have awayOut : ¬(resultRegion orig).Contains p := fun hit => resultAway p ⟨callerCell, hit⟩
    have awayHashDst : ¬hashDst.Contains p := by
      rw [show hashDst = hashOutput ((scratchData orig)) from child_output c outBlob h.copy]
      intro hit
      exact awayWork (regionSlice_inside _ _ _ w (by change _ ≤ 131232; decide) p hit)
    have hashCorner : hashedStack.Valid := h.result.caller.elim fun _ entry => entry.stackValid
    have writes := h.result.frame p
      (caller_outside_delta hashedStack hashCorner p (fun hit => noHashFrame p ⟨hit, hi⟩))
      (caller_outside_delta hashDst
        (by rw [show hashDst = hashOutput ((scratchData orig)) from child_output c outBlob h.copy]
            exact regionSlice_valid _ _ _ w (by change _ ≤ 131232; decide)) p awayHashDst)
    have childFrame := run.digestRun.frame p
      (fun hit => hit.elim (fun writes => noFrFrame p ⟨writes, hi⟩)
        (fun writes => awayOut (childOut ▸ writes)))
    exact childFrame.trans (writes.trans (committed_frame c outBlob h.copy p awayWork))
  have alignment : (orig.sp - 96#64).toNat % 16 = 0 :=
    Crypto.HMACSHA256.stackRegion_aligned orig.sp 96 c.stackAligned (by decide)
      (by exact Nat.le_trans (by decide : 96 ≤ 512) c.stackAvailable)
  refine ⟨disposition, ?_, ?_, ?_⟩
  · simp [Arm64.State.spAligned, disposition, mode_mask _ alignment]
  · intro i
    rw [disposition]
    apply linked_readable all
    apply caller_read_of_bytes
    intro j within
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have cell := slot (8 * i.val + j) (by have := i.isLt; omega)
    exact c.readable _ (.inr ⟨frameAll, by simp [frameAll, orig, exclusiveRegions],
      regionSlice_inside _ _ _ valid (by change _ ≤ 512; decide) _ cell⟩)
  · intro i
    rw [disposition]
    have cells : before.mem.read64 (orig.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem orig 96#64).read64 (orig.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact savedCell _ (slot _ (by have := i.isLt; have := j.isLt; omega))
    rw [cells]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)

def returnStart (s : State) := runDecoded Fragment.leaveSuccess.instructions s

theorem returnStart_pc (s : State) : (returnStart s).pc = s.pc + 8#64 := rfl

def returnEvents (s : State) :=
  Crypto.HMACSHA256.ARM64.decodedEvents Fragment.leaveSuccess.instructions s ++
    Crypto.HMACSHA256.ARM64.decodedEvents Fragment.exit.instructions (returnStart s)

theorem start_restoration {saved current : State} (ready : Restoration saved current) :
    Restoration saved (returnStart current) :=
  ⟨ready.stack, ready.aligned, ready.readable, ready.preserved⟩

end Crypto.Kzg.Challenge.ARM64
