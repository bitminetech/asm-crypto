import Proofs.KzgCellChallenge.X86Start
import Proofs.KzgCellChallenge.X86RecordLoop
import Proofs.KzgCellChallenge.X86HashPath

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

structure WorkspaceTrace {image : Image} {base : Val} (c : Invocation image base) (events : List Event) : Prop where
  phases : ∃ (a b : Cpu) (commitments records : List Event),
    CommitmentsTrace c 0 c.args.commitments.size (seeded c.cpu) a commitments ∧
    CommitmentLoop c c.args.commitments.size a ∧
    RecordsTrace c 0 c.args.entries.size (recordReset a) b records ∧
    RecordLoop c c.args.entries.size b ∧
    events = prepareEvents c.cpu ++ commitments ++
      (eventsFor Loop.commitments.guard a ++ eventsFor resetCode (commitGuard a)) ++
      records ++ eventsFor Loop.records.guard b

attribute [local irreducible] seeded commitNext recordReset recordGuard framed fullHeader

private theorem transcript_output {image : Image} {base : Val} (c : Invocation image base)
    {a b out : Cpu} (doneCommit : CommitmentLoop c c.args.commitments.size a)
    (doneRecord : RecordLoop c c.args.entries.size b)
    (doneMem : out.mem = b.mem)
    (resetMem : (recordReset a).mem = a.mem)
    (commitFrame : ∀ p, (∀ j, 0 ≤ j → j < 0 + c.args.commitments.size →
      ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) (commitmentOffset j) 48).Contains p) →
      a.mem.read p = (seeded c.cpu).mem.read p)
    (recordFrame : ∀ p, (∀ j, 0 ≤ j → j < 0 + c.args.entries.size →
      ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) (recordOffset c.args j) 2112).Contains p) →
      b.mem.read p = (recordReset a).mem.read p) :
    TranscriptOutput (byteView out.mem) (c.cpu.regs.get .rdx) c.args := by
  let work := c.args.work (c.cpu.regs.get .rdx)
  have workMem : work ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [work, exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ workMem)
  have cFits (j : Nat) (within : j < c.args.commitments.size) :
      commitmentOffset j + 48 ≤ work.bytes := by
    change _ ≤ workExtent _ _
    unfold commitmentOffset workExtent inputExtent
    omega
  have rFits (j : Nat) (within : j < c.args.entries.size) :
      recordOffset c.args j + 2112 ≤ work.bytes := by
    change _ ≤ workExtent _ _
    unfold recordOffset workExtent inputExtent
    omega
  have hdr (o w : Nat) (small : o + w ≤ 72) (p : Val)
      (inside : (regionSlice work o w).Contains p) :
      (byteView out.mem).cells p = (byteView (fullHeader c.cpu).mem).cells p := by
    have comm (j : Nat) (_ : 0 ≤ j) (within : j < 0 + c.args.commitments.size) :
        ¬(regionSlice work (commitmentOffset j) 48).Contains p := by
      have before : o + w ≤ commitmentOffset j := by unfold commitmentOffset; omega
      exact fun h => regionSlices_disjoint _ _ _ _ _ valid before (cFits j (by omega)) p ⟨inside, h⟩
    have row (j : Nat) (_ : 0 ≤ j) (within : j < 0 + c.args.entries.size) :
        ¬(regionSlice work (recordOffset c.args j) 2112).Contains p := by
      have before : o + w ≤ recordOffset c.args j := by unfold recordOffset; omega
      exact fun h => regionSlices_disjoint _ _ _ _ _ valid before (rFits j (by omega)) p ⟨inside, h⟩

    have firstMem : (seeded c.cpu).mem = (fullHeader c.cpu).mem := seeded_memory c
    rw [show out.mem = b.mem from doneMem]
    have reads := (recordFrame p row).trans ((congrArg (fun m : Mem => m.read p) resetMem).trans
      ((commitFrame p comm).trans (congrArg (fun m : Mem => m.read p) firstMem)))
    exact congrArg (fun x => Arm64.Memory.ofFn (fun _ => x) |>.cells p) reads
  have width : 72 ≤ work.bytes := by change _ ≤ workExtent _ _; unfold workExtent inputExtent; omega
  have word (off : Nat) (small : off + 8 ≤ 72) :
      (byteView out.mem).read64 (work.base + BitVec.ofNat 64 off) =
        (byteView (fullHeader c.cpu).mem).read64 (work.base + BitVec.ofNat 64 off) :=
    read64_eq_of_cells _ (fun i => hdr off 8 small _
      (caller_region_contains_offset _ (regionSlice_valid _ _ _ valid (by omega)) _ i.isLt))
  have baseWords := fixed_words c
  have size : (byteView out.mem).read64 (c.cpu.regs.get .rdx) = BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size) := by
    have low := word 0 (by decide)
    simp only [BitVec.add_zero] at low
    exact low.trans baseWords.1
  refine ⟨size, (word 8 (by decide)).trans baseWords.2.1, (word 16 (by decide)).trans baseWords.2.2.1, ?_, ?_, ?_⟩
  · intro k
    have hk : k.val < 48 := by simpa only [header_size] using k.isLt
    have spot := caller_region_contains_offset _ (regionSlice_valid work 24 48 valid width) k.val hk
    exact (read8_of_cell _ (hdr 24 48 (by decide) _ spot)).trans (baseWords.2.2.2 k)
  · intro i k
    have hk : k.val < 48 := by simpa only [ByteArray.size, Vector.size_toArray] using k.isLt
    have spot := caller_region_contains_offset _ (regionSlice_valid work (commitmentOffset i.val) 48 valid
      (cFits _ i.isLt)) k.val hk
    have away (j : Nat) (_ : 0 ≤ j) (inside : j < 0 + c.args.entries.size) :
        ¬(regionSlice work (recordOffset c.args j) 2112).Contains
          (commitmentDest c i.val + BitVec.ofNat 64 k.val) :=
      fun h => regionSlices_disjoint _ _ _ _ _ valid
        (by unfold commitmentOffset recordOffset; have := i.isLt; omega) (rFits _ (by omega)) _ ⟨spot, h⟩
    rw [show out.mem = b.mem from doneMem]
    have equal := (recordFrame _ away).trans (congrArg (fun m : Mem =>
      m.read (commitmentDest c i.val + BitVec.ofNat 64 k.val)) resetMem)
    rw [byteView_read]
    have current := doneCommit.rows i (by simpa only [Nat.zero_add] using i.isLt) k
    rw [byteView_read] at current
    exact equal.trans current
  · intro i
    rw [show out.mem = b.mem from doneMem]
    exact doneRecord.rows i (by simpa only [Nat.zero_add] using i.isLt)

theorem reconstruct_transcript {image : Image} {base : Val} (c : Invocation image base) :
    ∃ state events, LinkedReplay (family image base) c.authority c.cpu events state ∧ TranscriptReady c state ∧ WorkspaceTrace c events := by
  let work := c.args.work (c.cpu.regs.get .rdx)
  let first := seeded c.cpu
  obtain ⟨initialEvents, prepare, prepareShape⟩ := prepare_path c
  have start := initial_loop c prepare
  have known := prepare.keeps_code c.wrapper_authority c.loaded
  obtain ⟨a, commitments, nativeCommit, doneCommit, commitShape, commitFrame⟩ :=
    replay_commitments start known c.args.commitments.size (by simp)
  have aCode := nativeCommit.keeps_code c.wrapper_authority known
  have commitDone : CommitmentLoop c c.args.commitments.size a := by simpa only [Nat.zero_add] using doneCommit
  obtain ⟨switch, resetPath, readyRecords, resetMem, resetShape⟩ := enter_records commitDone aCode
  have bCode := resetPath.keeps_code c.wrapper_authority aCode
  obtain ⟨b, records, nativeRecord, doneRecord, recordShape, recordFrame⟩ :=
    replay_records readyRecords bCode c.args.entries.size (by simp)
  have outCode := nativeRecord.keeps_code c.wrapper_authority bCode
  have recordsDone : RecordLoop c c.args.entries.size b := by simpa only [Nat.zero_add] using doneRecord
  obtain ⟨exitEvents, exitPath, pc, registers, doneMem, live, df, exitShape⟩ := record_exit recordsDone outCode
  let out := recordGuard b
  have ext := transcript_output c commitDone recordsDone doneMem resetMem commitFrame recordFrame
  have reg (r : GPR) : out.regs.get r = b.regs.get r := congrArg (fun f => f.get r) registers
  have cursor : out.regs.get .rdi = (c.args.digest (c.cpu.regs.get .rdx)).base := by
    rw [reg, recordsDone.dest]
    rfl
  have ran := ((((prepare.append nativeCommit).append resetPath).append nativeRecord).append exitPath)
  refine ⟨out, _, ran, ⟨ext, pc, (reg _).trans recordsDone.work,
    (reg _).trans recordsDone.result, cursor, (reg _).trans recordsDone.stack, live, df, ?_⟩, ?_⟩
  · intro p away
    have valid : work.Valid := work_valid c
    have cFits (j : Nat) (within : j < c.args.commitments.size) : commitmentOffset j + 48 ≤ work.bytes := by
      change _ ≤ workExtent _ _
      unfold commitmentOffset workExtent inputExtent
      omega
    have rFits (j : Nat) (within : j < c.args.entries.size) : recordOffset c.args j + 2112 ≤ work.bytes := by
      change _ ≤ workExtent _ _
      unfold recordOffset workExtent inputExtent
      omega
    have row (j : Nat) (_ : 0 ≤ j) (atRow : j < 0 + c.args.entries.size) :
        ¬(regionSlice work (recordOffset c.args j) 2112).Contains p := fun hit =>
      away (regionSlice_inside _ _ _ valid (rFits _ (by omega)) _ hit)
    have addr (j : Nat) (_ : 0 ≤ j) (atCommit : j < 0 + c.args.commitments.size) :
        ¬(regionSlice work (commitmentOffset j) 48).Contains p := fun hit =>
      away (regionSlice_inside _ _ _ valid (cFits _ (by omega)) _ hit)
    rw [show out.mem = b.mem from doneMem]
    exact (recordFrame p row).trans
      ((congrArg (fun m : Mem => m.read p) resetMem).trans
        ((commitFrame p addr).trans (prepare_outside c p away)))

  · refine ⟨a, b, commitments, records, commitShape, commitDone, recordShape, recordsDone, ?_⟩
    rw [prepareShape, resetShape, exitShape]

end Crypto.Kzg.CellChallenge.X86_64
