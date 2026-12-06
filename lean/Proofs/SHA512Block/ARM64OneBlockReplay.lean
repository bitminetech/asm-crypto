import Proofs.SHA512Block.ARM64CompressionReplay
import Proofs.SHA512Block.ARM64OneBlockCall

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

private theorem run_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s <;> simp_all [runDecoded]

private theorem gate_checked : checkStraightLine blockProgram 0 (blockEntry.take 2) = true := by decide +kernel
private theorem begin_checked : checkStraightLine blockProgram 8 (blockEntry.drop 2) = true := by decide +kernel
private theorem tail_checked : checkStraightLine blockProgram 908 (blockReturn.take 2) = true := by decide +kernel
private theorem leave_checked : checkStraightLine blockProgram 916 (blockReturn.drop 2) = true := by decide +kernel

private theorem exitGate (s : Arm64.State) (one : s.readReg64 .x2 = 1#64) :
    let mid := runDecoded (blockReturn.take 2) s
    mid.pc = s.pc + 8#64 ∧ mid.status = s.status := by
  have num : s.regs.regs 2#5 = 1#64 := one
  simp (config := {decide := true}) [blockReturn, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPState, num, BitVec.add_assoc]

private theorem entry_replays (base : Word) (s : Arm64.State) (one : s.readReg64 .x2 = 1#64)
    (pc : s.pc = base) (loaded : (blockProgram base).CodeLoaded s.mem) (running : s.status = .Running) :
    BlockPath base s (oneBlockEntry s) := by
  let mid := runDecoded (blockEntry.take 2) s
  have route := oneBlockGate_effect s one
  have first : BlockPath base s mid :=
    BlockPath.fragment gate_checked (by simpa using pc) loaded (route.2.trans running)
  have middle : mid.pc = base + BitVec.ofNat 64 8 := (route.1.trans (congrArg (· + 8#64) pc))
  have status : (runDecoded (blockEntry.drop 2) mid).status = .Running := by
    unfold mid
    rw [← run_append, List.take_append_drop]
    exact (oneBlockEntry_effect s one).status.trans running
  have rest := BlockPath.fragment begin_checked middle (first.keepCode loaded) status
  unfold mid at rest
  rw [← run_append, List.take_append_drop] at rest
  exact first.trans rest

private theorem exit_replays (base : Word) (s : Arm64.State) (one : s.readReg64 .x2 = 1#64)
    (pc : s.pc = base + 908#64) (loaded : (blockProgram base).CodeLoaded s.mem)
    (running : s.status = .Running) : BlockPath base s (runDecoded blockReturn s) := by
  let mid := runDecoded (blockReturn.take 2) s
  have route := exitGate s one
  have first : BlockPath base s mid :=
    BlockPath.fragment tail_checked pc loaded (route.2.trans running)
  have middle : mid.pc = base + BitVec.ofNat 64 916 := by
    rw [show mid.pc = _ from route.1, pc, BitVec.add_assoc]
    rfl
  have status : (runDecoded (blockReturn.drop 2) mid).status = .Running := by
    unfold mid
    rw [← run_append, List.take_append_drop]
    exact (oneBlockExit_effect s one).status.trans running
  have rest := BlockPath.fragment leave_checked middle (first.keepCode loaded) status
  unfold mid at rest
  rw [← run_append, List.take_append_drop] at rest
  exact first.trans rest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem oneBlock_replays (base : Word) (s : Arm64.State) (inv : OneBlockInput s) (pc : s.pc = base)
    (loaded : (blockProgram base).CodeLoaded s.mem) (running : s.status = .Running) :
    BlockPath base s (oneBlockReturn s) ∧ OneBlockResult s (oneBlockReturn s) := by
  let prepared := oneBlockEntry s
  let finished := compressorDigest prepared
  have entry := oneBlockEntry_effect s inv.one
  have front := entry_replays base s inv.one pc loaded running
  have startPC : prepared.pc = base + 16#64 := by rw [show prepared.pc = _ from entry.pc, pc]
  have inside : BlockPath base prepared finished :=
    compressor_replays base prepared inv.prepared startPC (front.keepCode loaded) (entry.status.trans running)
  have middle := front.trans inside
  have whereDone := compressorDigest_control prepared inv.prepared
  have finishPC : finished.pc = base + 908#64 := by
    rw [show finished.pc = _ from whereDone.pc, startPC, BitVec.add_assoc]
    rfl
  have ready : finished.readReg64 .x2 = 1#64 := whereDone.blocks.trans entry.count
  obtain ⟨_, _, full, _⟩ := inside
  have replay := middle.trans (exit_replays base finished ready finishPC (middle.keepCode loaded) full.done_running)
  exact ⟨replay, runOneBlock_result s inv⟩

end Crypto.SHA512Block.ARM64
