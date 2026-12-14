import Proofs.KzgCellChallenge.ARMDispatch
import Proofs.KzgCellChallenge.ARMChildren
import Proofs.KzgChallenge.ARMCallees
import Proofs.KzgChallenge.ARMMemory

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ShaCallResult)

structure HashPath {image : Image} {base : Word} (c : Invocation image base)
    (transcript hashed : State) (front trace : List InstructionObservation) : Prop where
  ready : TranscriptBuilt c transcript
  startup : LinkedExecution (text image base) (framed c.cpu) front (CallSite.hash.entry image base transcript)
  preparationTrace : front = transcriptEvents c.cpu c.args.commitments.size c.args.entries.size ++ callEvents .hash image transcript
  run : HashRun c (CallSite.hash.entry image base transcript) hashed trace
  call : HashResult c (CallSite.hash.entry image base transcript) hashed
  value : Crypto.Kzg.FrFromDigest.digestAt hashed.mem (c.args.digest (c.cpu.readReg64 .x2)).base =
    (Crypto.Reference.sha256 c.args.sha).2

open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.Kzg.FrFromDigest.ARM64 (codeRegion multiplyRegion)

theorem HashPath.unchanged {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed : State} {front trace : List InstructionObservation}
    (run : HashPath c transcript hashed front trace) (p : Word) (outside : ¬c.scope.exclusive p) :
    hashed.mem.cells p = (framed c.cpu).mem.cells p := by
  refine (run.call.frame p ?_ ?_).trans (Crypto.Kzg.Challenge.ARM64.linked_frame
    run.startup (framed_permissions c) p outside run.ready.running)
  · rw [hash_stack run.ready]
    have fm : frame c.cpu ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2)
        (frame c.cpu) := by simp [exclusive]
    exact fun hit => outside ⟨_, fm, regionSlice_inside _ _ _
      (c.geometry.valid _ (List.mem_append_right _ fm)) (by change _ ≤ 512; decide) p hit⟩
  · rw [hash_output run.ready]
    exact fun hit => outside ⟨c.args.work (c.cpu.readReg64 .x2), by simp [exclusive], digest_inside (work_valid c) p hit⟩

theorem HashPath.loaded {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed : State} {front trace : List InstructionObservation}
    (run : HashPath c transcript hashed front trace) (r : Routine) (body : r ≠ .entry) (child : r ≠ .sha) :
    (text image base r).CodeLoaded hashed.mem := by
  obtain ⟨align, fits, bytes⟩ := codeLoaded_iff.mp (framed_loaded c r)
  apply codeLoaded_iff.mpr
  refine ⟨align, fits, ?_⟩
  intro j hj
  have inside (a : Region) (mem : a ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)))
      (fit : j < a.bytes) : ¬c.scope.exclusive (a.base + BitVec.ofNat 64 j) := by
    rintro ⟨w, member, hit⟩
    exact c.geometry.readWrite w member a mem _ ⟨hit, caller_region_contains_offset a
      (c.geometry.valid _ (List.mem_append_left _ mem)) j fit⟩
  have away : ¬c.scope.exclusive ((text image base r).base + BitVec.ofNat 64 j) := by
    cases r with
    | wrapper =>
      apply inside ⟨base, 348⟩ (by simp [shared, codeRegions])
      have size : (text image base .wrapper).code.length = 348 := by
        change (text image 0#64 .wrapper).code.length = _
        cases image <;> decide +kernel
      rw [size] at hj
      exact hj
    | digest => exact inside (codeRegion (digestBase image base)) (by simp [shared, codeRegions]) hj
    | multiply => exact inside (multiplyRegion (digestBase image base)) (by simp [shared, codeRegions]) hj
    | entry => exact (body rfl).elim
    | sha => exact (child rfl).elim
  have cell := run.unchanged _ away
  simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cell] using bytes j hj

theorem HashPath.exitPC {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed : State} {front trace : List InstructionObservation}
    (path : HashPath c transcript hashed front trace) : hashed.pc = base + 308#64 := path.call.returnAddress

theorem HashPath.digest_arguments {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed : State} {front trace : List InstructionObservation}
    (path : HashPath c transcript hashed front trace) :
    let entry := CallSite.digest.entry image base hashed
    entry.readReg64 .x1 = c.cpu.readReg64 .x0 ∧
      entry.readReg64 .x0 = (c.args.digest (c.cpu.readReg64 .x2)).base ∧
      entry.sp = c.cpu.sp - 96#64 ∧ entry.status = .Running := by
  have r := hash_regs path.ready
  have result : hashed.readReg64 .x19 = (CallSite.hash.entry image base transcript).readReg64 .x19 :=
    congrFun path.call.abi.nonvolatile ⟨1, by decide⟩
  have cursor : hashed.readReg64 .x24 = (CallSite.hash.entry image base transcript).readReg64 .x24 :=
    congrFun path.call.abi.nonvolatile ⟨6, by decide⟩
  exact ⟨result.trans r.2.2.1, cursor.trans r.2.2.2.1, path.call.abi.stack.trans r.2.2.2.2, path.call.running⟩

end Crypto.Kzg.CellChallenge.ARM64
