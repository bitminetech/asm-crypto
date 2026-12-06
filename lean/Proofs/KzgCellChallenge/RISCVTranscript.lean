import Proofs.KzgCellChallenge.RISCVPreparePath
import Proofs.KzgCellChallenge.RISCVRecordLoop
import Proofs.KzgCellChallenge.RISCVHashPath
import Proofs.KzgCellChallenge.RISCVSavedFrame

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.RISCV64 (Op execute Replay)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

def transcriptOps (m n : Nat) : List Op :=
  prepareOps ++ commitmentLoopOps m ++ (Loop.commitments.guard ++ reset) ++
    recordLoopOps n ++ Loop.records.guard

theorem reconstruct_transcript {image : Image} {base : Addr} (c : Invocation image base) :
    ∃ state events, Replay image.chunks base c.cpu (transcriptOps c.args.commitments.size c.args.entries.size)
      events state ∧ TranscriptReady c state := by
  let work := c.args.work (c.cpu.reg 12#5)
  let first := seeded c.cpu
  obtain ⟨initialEvents, prepare, start⟩ := prepare_path c
  obtain ⟨known, grants⟩ := prepare.keeps_code c.wrapper c.wrapper_grants
  obtain ⟨a, commitments, nativeCommit, doneCommit, commitFrame⟩ :=
    replay_commitments start known grants c.args.commitments.size (by simp)
  obtain ⟨aCode, aGrant⟩ := nativeCommit.keeps_code known grants
  have commitDone : CommitmentLoop c c.args.commitments.size a := by simpa only [Nat.zero_add] using doneCommit
  obtain ⟨switch, resetPath, readyRecords, resetMem⟩ := enter_records commitDone aCode aGrant
  obtain ⟨bCode, bGrant⟩ := resetPath.keeps_code aCode aGrant
  obtain ⟨b, records, nativeRecord, doneRecord, recordFrame⟩ :=
    replay_records readyRecords bCode bGrant c.args.entries.size (by simp)
  obtain ⟨outCode, outGrant⟩ := nativeRecord.keeps_code bCode bGrant
  have recordsDone : RecordLoop c c.args.entries.size b := by simpa only [Nat.zero_add] using doneRecord
  obtain ⟨exitEvents, exitPath, pc, doneMem, registers⟩ := record_exit recordsDone outCode outGrant
  let out := recordChecked b
  have workMem : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [work, exclusive]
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
  have hdr (o w : Nat) (small : o + w ≤ 72) (p : Addr)
      (inside : (regionSlice work o w).Contains p) :
      out.mem.cells p = (doneDomain c.cpu).mem.cells p := by
    have comm (j : Nat) (_ : 0 ≤ j) (within : j < 0 + c.args.commitments.size) :
        ¬(regionSlice work (commitmentOffset j) 48).Contains p := by
      have before : o + w ≤ commitmentOffset j := by unfold commitmentOffset; omega
      exact fun h => regionSlices_disjoint _ _ _ _ _ valid before (cFits j (by omega)) p ⟨inside, h⟩
    have row (j : Nat) (_ : 0 ≤ j) (within : j < 0 + c.args.entries.size) :
        ¬(regionSlice work (recordOffset c.args j) 2112).Contains p := by
      have before : o + w ≤ recordOffset c.args j := by unfold recordOffset; omega
      exact fun h => regionSlices_disjoint _ _ _ _ _ valid before (rFits j (by omega)) p ⟨inside, h⟩
    have unchanged (t : CPU) : (execute seedCode t).mem = t.mem := by rw [seed_effect]; rfl
    have firstMem : first.mem = (doneDomain c.cpu).mem := unchanged _
    rw [show out.mem = b.mem from doneMem]
    exact (recordFrame p row).trans ((congrArg (fun m : Arm64.Memory => m.cells p) resetMem).trans
      ((commitFrame p comm).trans (congrArg (fun m : Arm64.Memory => m.cells p) firstMem)))
  have width : 72 ≤ work.bytes := by change _ ≤ workExtent _ _; unfold workExtent inputExtent; omega
  have word (off : Nat) (small : off + 8 ≤ 72) :
      out.mem.read64 (work.base + BitVec.ofNat 64 off) =
        (doneDomain c.cpu).mem.read64 (work.base + BitVec.ofNat 64 off) :=
    read64_eq_of_cells _ (fun i => hdr off 8 small _
      (caller_region_contains_offset _ (regionSlice_valid _ _ _ valid (by omega)) _ i.isLt))
  have baseWords := fixed_words c
  have size : out.mem.read64 (c.cpu.reg 12#5) = BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size) := by
    have low := word 0 (by decide)
    simp only [BitVec.add_zero] at low
    exact low.trans baseWords.1
  have ext : TranscriptOutput out.mem (c.cpu.reg 12#5) c.args := by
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
      have equal := (recordFrame _ away).trans (congrArg (fun m : Arm64.Memory =>
        m.cells (commitmentDest c i.val + BitVec.ofNat 64 k.val)) resetMem)
      exact (read8_of_cell _ equal).trans (doneCommit.rows i (by simpa using i.isLt) k)
    · intro i
      rw [show out.mem = b.mem from doneMem]
      exact doneRecord.rows i (by simpa using i.isLt)
  have cursor : out.reg 22#5 = (c.args.digest (c.cpu.reg 12#5)).base := by
    rw [show out.reg 22#5 = b.reg 22#5 from registers _, recordsDone.dest]
    rfl
  have ran := ((((prepare.append nativeCommit).append resetPath).append nativeRecord).append exitPath)
  refine ⟨out, _, ran, ext, pc, (registers _).trans doneRecord.work,
    (registers _).trans doneRecord.result, cursor, (registers _).trans doneRecord.stack, ?_⟩
  intro p away
  have row (j : Nat) (_ : 0 ≤ j) (atRow : j < 0 + c.args.entries.size) :
      ¬(regionSlice work (recordOffset c.args j) 2112).Contains p := fun hit =>
    away (regionSlice_inside _ _ _ valid (rFits _ (by omega)) _ hit)
  have addr (j : Nat) (_ : 0 ≤ j) (atCommit : j < 0 + c.args.commitments.size) :
      ¬(regionSlice work (commitmentOffset j) 48).Contains p := fun hit =>
    away (regionSlice_inside _ _ _ valid (cFits _ (by omega)) _ hit)
  rw [show out.mem = b.mem from doneMem]
  exact (recordFrame p row).trans
    ((congrArg (fun m : Arm64.Memory => m.cells p) resetMem).trans
      ((commitFrame p addr).trans (seeded_outside_work c p away)))

end Crypto.Kzg.CellChallenge.RISCV64
