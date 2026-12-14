import Proofs.KzgCellChallenge.ARMRecordLoop
import Proofs.KzgCellChallenge.ARMCommitFrame
import Proofs.KzgCellChallenge.ARMPlatform

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State Reg)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.Kzg.Challenge.ARM64 (keepPlatformRegister)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_word writeWords_outside read64_eq_of_cells)

theorem metadata_read {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (start : WorkspaceStart c s) (i : Fin 3) :
    s.mem.read64 (c.cpu.readReg64 .x2 + BitVec.ofNat 64 (8 * i.val)) =
      metadataWord (BitVec.ofNat 64 c.args.commitments.size) (BitVec.ofNat 64 c.args.entries.size) i.val := by
  have word := writeWords_word (framed c.cpu).mem (c.cpu.readReg64 .x2)
    (metadataWord (BitVec.ofNat 64 c.args.commitments.size) (BitVec.ofNat 64 c.args.entries.size))
    3 i.val i.isLt (by decide)
  rw [start.memory, ← word]
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have within : 8 * i.val + j.val < 24 := by have := i.isLt; have := j.isLt; omega
  have arith : (c.cpu.readReg64 .x2 + BitVec.ofNat 64 (8 * i.val + j.val) -
      (c.cpu.readReg64 .x2 + 24#64)).toNat =
      (BitVec.ofNat 64 (8 * i.val + j.val) - 24#64).toNat := by
    congr 1
    bv_omega
  have wrapped : BitVec.ofNat 64 (8 * i.val + j.val) - 24#64 =
      BitVec.ofNat 64 (8 * i.val + j.val + (2 ^ 64 - 24)) := by
    rw [BitVec.ofNat_add (8 * i.val + j.val) (2 ^ 64 - 24), show BitVec.ofNat 64 (2 ^ 64 - 24) = (-24#64) by decide]
    exact BitVec.sub_eq_add_neg _ _
  rw [arith, wrapped, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

structure TranscriptBuilt {image : Image} {base : Word} (c : Invocation image base) (s : State) : Prop where
  pc : s.pc = base + 296#64
  result : s.readReg64 .x19 = c.cpu.readReg64 .x0
  work : s.readReg64 .x21 = c.cpu.readReg64 .x2
  cursor : s.readReg64 .x24 = (c.args.digest (c.cpu.readReg64 .x2)).base
  stack : s.sp = c.cpu.sp - 96#64
  running : s.status = .Running
  view : SharedView c s
  platform : RegisterFrame keepPlatformRegister c.cpu s
  bytes : TranscriptOutput s.mem (c.cpu.readReg64 .x2) c.args
  frame : ∀ p, ¬(allCommitments c).Contains p → ¬(allRecords c).Contains p →
    s.mem.cells p = (runDecoded prepare c.cpu).mem.cells p

def transcriptEvents (s : State) (m n : Nat) : List InstructionObservation :=
  let initial := runDecoded prepare s
  let commitments := commitmentTurns m initial
  let exitCommitments := runDecoded (test .commitments) commitments
  let seed := runDecoded (RecordFragment.ops .begin) exitCommitments
  let records := recordTurns seed n
  decodedEvents afterGuard (framed s) ++ commitmentLoopEvents initial m ++ decodedEvents (test .commitments) commitments ++
    decodedEvents (RecordFragment.ops .begin) exitCommitments ++ recordLoopEvents seed n ++ decodedEvents (test .cells) records

set_option maxRecDepth 8192 in
theorem build_transcript {image : Image} {base : Word} (c : Invocation image base) :
    ∃ out events, LinkedExecution (text image base) (framed c.cpu) events out ∧ TranscriptBuilt c out ∧
      (text image base .wrapper).CodeLoaded out.mem ∧
      events = transcriptEvents c.cpu c.args.commitments.size c.args.entries.size := by
  let initial := runDecoded prepare c.cpu
  let commitments := commitmentTurns c.args.commitments.size initial
  let exitCommitments := runDecoded (test .commitments) commitments
  let seed := runDecoded (RecordFragment.ops .begin) exitCommitments
  let records := recordTurns seed c.args.entries.size
  let out := runDecoded (test .cells) records
  obtain ⟨commEvents, commPath, beginPC, commLoop, _, _, _, startLive, startLoad, commTrace⟩ := commitments_complete c
  have start := records_start commLoop
  obtain ⟨clearEvents, cleared, seedLoaded, resetTrace⟩ := record_replay .begin exitCommitments beginPC startLoad start.running
  obtain ⟨recordEvents, recordPath, done, loopLoad, recTrace⟩ := records_path start seedLoaded c.args.entries.size (by omega)
  have guard := record_checked_guard done (by omega)
  have exitLive := guard.2.2.2.2.trans done.running
  obtain ⟨lastEvents, last, kept, lastTrace⟩ := record_replay .guard records done.pc loopLoad exitLive
  have finalPC : out.pc = base + 296#64 := by simpa only [if_pos rfl] using guard.1
  have outMem : out.mem = records.mem := guard.2.1
  have keepsReg (r : Reg) : out.readReg64 r = records.readReg64 r := by
    have regs : out.regs = records.regs := guard.2.2.1
    have sp : out.sp = records.sp := guard.2.2.2.1
    simp only [Arm64.State.readReg64, regs, sp]
  have frame (p : Word) (awayCom : ¬(allCommitments c).Contains p) (awayRec : ¬(allRecords c).Contains p) :
      out.mem.cells p = initial.mem.cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) outMem).trans
      ((done.frame p awayRec).trans (commitments_frame (prep_serial c) _ (by omega) p awayCom))
  have metadata (i : Fin 3) : out.mem.read64 (c.cpu.readReg64 .x2 + BitVec.ofNat 64 (8 * i.val)) =
      metadataWord (BitVec.ofNat 64 c.args.commitments.size) (BitVec.ofNat 64 c.args.entries.size) i.val := by
    rw [← metadata_read (prep_serial c) i]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have fits : 8 * i.val + j.val < 24 := by have := i.isLt; have := j.isLt; omega
    let work := c.args.work (c.cpu.readReg64 .x2)
    have capacity : work.bytes = 72 + 48 * c.args.commitments.size + 2112 * c.args.entries.size + 32 := by
      rfl
    have validity := regionSlice_valid work 0 24 (work_valid c) (by rw [capacity]; omega)
    have point := caller_region_contains_offset _ validity (8 * i.val + j.val) fits
    have place : (regionSlice work 0 24).base = c.cpu.readReg64 .x2 := by simp [regionSlice, work, Inputs.work, workspace]
    rw [place] at point
    apply frame
    · intro hit
      exact regionSlices_disjoint work 0 24 72 (48 * c.args.commitments.size) (work_valid c) (by decide)
        (by rw [capacity]; omega) _ ⟨point, hit⟩
    · intro hit
      exact regionSlices_disjoint work 0 24 (recordOffset c.args 0) (2112 * c.args.entries.size)
        (work_valid c) (by unfold recordOffset; omega) (by rw [capacity]; unfold recordOffset; omega) _ ⟨point, hit⟩
  have recordExtent : recordOffset c.args 0 + 2112 * c.args.entries.size ≤ workExtent c.args.commitments.size c.args.entries.size := by
    unfold recordOffset workExtent inputExtent
    omega
  have initialPlatform := decoded_register_frame keepPlatformRegister prepare c.cpu (by decide +kernel)
  have committed := commitments_platform initial c.args.commitments.size
  have commitGuard := decoded_register_frame keepPlatformRegister (test .commitments) commitments (by decide +kernel)
  have reset := decoded_register_frame keepPlatformRegister (RecordFragment.ops .begin) exitCommitments (by decide +kernel)
  have recorded := record_loop_platform seed c.args.entries.size
  have finalGuard := decoded_register_frame keepPlatformRegister (test .cells) records (by decide +kernel)
  have platform : RegisterFrame keepPlatformRegister c.cpu out :=
    ((((initialPlatform.trans committed).trans commitGuard).trans reset).trans recorded).trans finalGuard
  have storage := metadata_words c.args.commitments.size c.args.entries.size
  refine ⟨out, commEvents ++ clearEvents ++ recordEvents ++ lastEvents,
    ((commPath.append cleared).append recordPath).append last, ⟨finalPC,
      (keepsReg _).trans done.result, (keepsReg _).trans done.work, ?_,
      guard.2.2.2.1.trans done.stack, exitLive, ?_, platform, ?_, frame⟩, kept, ?_⟩
  · exact (keepsReg _).trans done.cursor
  · refine ⟨?_, ?_, ?_⟩
    · intro p
      rw [outMem]
      exact done.view.permissions p
    · intro p held
      rw [outMem]
      exact done.view.cells p held
    · intro p n allowed
      rw [outMem]
      exact done.view.readable p n allowed
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ms := (metadata 0).trans storage.1
      simpa only [Fin.val_zero, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using ms
    · exact (metadata 1).trans storage.2.1
    · exact (metadata 2).trans storage.2.2
    · rw [outMem]
      apply span_before c (off := 24) (written := recordOffset c.args 0) (length := 2112 * c.args.entries.size)
        (by rw [header_size]; unfold recordOffset; omega) recordExtent done.frame
      exact commLoop.header
    · intro j
      rw [outMem]
      apply span_before c (off := 72 + 48 * j.val) (written := recordOffset c.args 0) (length := 2112 * c.args.entries.size)
        (by simp only [ByteArray.size, Vector.size_toArray]; unfold recordOffset; have := j.isLt; omega)
        recordExtent done.frame
      exact commLoop.rows j j.isLt
    · intro j
      rw [outMem]
      exact done.rows j j.isLt
  · rw [commTrace, resetTrace, recTrace, lastTrace]
    rfl

end Crypto.Kzg.CellChallenge.ARM64
