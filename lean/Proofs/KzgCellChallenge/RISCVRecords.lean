import Proofs.KzgCellChallenge.RISCVIndexStore
import Proofs.KzgCellChallenge.RISCVPayload
import Proofs.KzgCellChallenge.RecordEncoding

set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_subset)
open Crypto.Poly1305.RISCV64 (Op execute DataGrants Replay loaded CodeGrants fragment_replay)
open Crypto.ARM64.Imported (read8_of_cell)

def indexPhase (cell : Bool) (s : CPU) : CPU := endianState (indexSite cell) (execute (indexArgs cell) s)
def bothIndices (s : CPU) := indexPhase true (indexPhase false s)

structure RecordArgs {image : Image} {base : Addr} (c : Invocation image base)
    (i : Fin c.args.entries.size) (s : CPU) : Prop where
  view : MemoryView c s.mem
  request : s.reg 18#5 = c.request.base
  index : s.reg 23#5 = BitVec.ofNat 64 i.val
  dest : s.reg 22#5 = recordDest c i.val

theorem index_phase_register (cell : Bool) (s : CPU) (r : Reg)
    (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) (h7 : r ≠ 7#5) (h14 : r ≠ 14#5) :
    (indexPhase cell s).reg r = s.reg r := by
  have first : (execute (indexArgs cell) s).reg r = s.reg r := by
    apply execute_keeps_register
    have kept : ∀ target : Reg, target ≠ 6#5 → target ≠ 7#5 → target ≠ 14#5 →
        (indexArgs cell).all (fun op => !(op.target == some target)) = true := by
      cases cell <;> decide +kernel
    exact kept r h6 h7 h14
  have reg (t : CPU) : (endianState (indexSite cell) t).reg r = t.reg r := by
    unfold endianState
    rw [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put]
    by_cases zero : r = (0 : Reg)
    · rw [if_pos zero, zero]
      exact (Crypto.RISCV64.reg_zero t).symm
    · rw [if_neg zero, if_neg h5, Crypto.RISCV64.reg_advance]
  exact (reg _).trans first

theorem preserve_scale (cell : Bool) (s : CPU) :
    (endianState (indexSite cell) s).reg 7#5 = s.reg 7#5 := by
  simp (config := {decide := true}) [endianState, Crypto.RISCV64.reg_write,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

structure IndexPhase {image : Image} {base : Addr} {c : Invocation image base}
    {i : Fin c.args.entries.size} {s : CPU} (ready : RecordArgs c i s) (cell : Bool) : Prop where
  next : RecordArgs c i (indexPhase cell s)
  grants : DataGrants (indexArgs cell) s
  written : IndexWrite c (execute (indexArgs cell) s) i cell
  scaled : (indexPhase cell s).reg 7#5 = (indexPhase cell s).reg 23#5 <<< 3
  length : (indexPhase cell s).pc = s.pc + (if cell then 74#64 else 78#64)
  outside : ∀ p, ¬(regionSlice (c.args.work (c.cpu.reg 12#5)) (indexOffset c.args i.val cell) 8).Contains p →
    (indexPhase cell s).mem.cells p = s.mem.cells p

theorem index_phase {image : Image} {base : Addr} {c : Invocation image base}
    {i : Fin c.args.entries.size} {s : CPU} (ready : RecordArgs c i s) (cell : Bool)
    (scaled : cell = true → s.reg 7#5 = s.reg 23#5 <<< 3) :
    IndexPhase ready cell := by
  let t := execute (indexArgs cell) s
  have effect := index_arguments s cell scaled
  obtain ⟨grants, value⟩ := index_ready ready.view ready.request i ready.index cell scaled
  have keep : MemoryView c t.mem := effect.2.2.2.2.symm ▸ ready.view
  have written := index_write keep i cell (effect.2.2.2.1.trans ready.dest) value
  have passive (r : Reg) (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) (h7 : r ≠ 7#5) (h14 : r ≠ 14#5) :=
    index_phase_register cell s r h5 h6 h7 h14
  have idx := passive 23#5 (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨written.view,
    (passive 18#5 (by decide) (by decide) (by decide) (by decide)).trans ready.request,
    idx.trans ready.index, (passive 22#5 (by decide) (by decide) (by decide) (by decide)).trans ready.dest⟩,
    grants, written, ?_, ?_, ?_⟩
  · change (endianState (indexSite cell) t).reg 7#5 = _
    rw [preserve_scale]
    rw [effect.2.2.1, idx]
  · change t.pc + 64#64 = _
    rw [show t.pc = _ from effect.1, BitVec.add_assoc]
    cases cell <;> rfl
  · intro p outside
    exact (written.outside p outside).trans (congrArg (fun m : Arm64.Memory => m.cells p) effect.2.2.2.2)

theorem index_phase_replay {image : Image} {base : Addr} {c : Invocation image base}
    {i : Fin c.args.entries.size} {s : CPU} (ready : RecordArgs c i s) (cell : Bool)
    (scaled : cell = true → s.reg 7#5 = s.reg 23#5 <<< 3)
    (pc : s.pc = base + BitVec.ofNat 64 (if cell then 386 else 308))
    (code : loaded image.chunks base s) (exec : CodeGrants image.chunks base s) :
    ∃ seen, Replay image.chunks base s (indexArgs cell ++ endianCode (indexSite cell)) seen (indexPhase cell s) := by
  have effect := index_arguments s cell scaled
  have phase := index_phase ready cell scaled
  have checked := exact_arguments image
  have exactIndex : Crypto.Poly1305.RISCV64.checkFragment image.chunks
      (if cell then 386 else 308) (indexArgs cell) = true := by
    cases cell
    · exact checked.2.1
    · exact checked.2.2.1
  obtain ⟨indexes, reads⟩ := fragment_replay exactIndex pc code exec phase.grants
  obtain ⟨known, allowed⟩ := reads.keeps_code code exec
  have stored : (execute (indexArgs cell) s).pc = base + BitVec.ofNat 64 (indexSite cell).offset := by
    rw [effect.1, pc, BitVec.add_assoc]
    cases cell <;> rfl
  obtain ⟨writes, stored⟩ := endian_path (indexSite cell) stored known allowed phase.written.grants
  exact ⟨indexes ++ writes, reads.append stored⟩

end Crypto.Kzg.CellChallenge.RISCV64
