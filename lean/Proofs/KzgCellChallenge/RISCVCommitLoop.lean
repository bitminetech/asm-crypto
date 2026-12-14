import Proofs.KzgCellChallenge.RISCVCommitRound
import Proofs.KzgCellChallenge.HashCall

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.Poly1305.RISCV64 (execute Replay loaded DataGrants CodeGrants checkFragment fragment_replay data_grants_of_events dataEvents)

structure CommitmentLoop {image : Image} {base : Addr} (c : Invocation image base) (i : Nat) (s : CPU) : Prop where
  view : MemoryView c s.mem
  pc : s.pc = base + 260#64
  index : s.reg 23#5 = BitVec.ofNat 64 i
  limit : s.reg 20#5 = BitVec.ofNat 64 c.args.commitments.size
  count : s.reg 21#5 = BitVec.ofNat 64 c.args.entries.size
  dest : s.reg 22#5 = commitmentDest c i
  request : s.reg 18#5 = c.request.base
  result : s.reg 9#5 = c.cpu.reg 10#5
  work : s.reg 19#5 = c.cpu.reg 12#5
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 112#64
  rows : ∀ j : Fin c.args.commitments.size, j.val < i →
    ByteSpan s.mem (commitmentDest c j.val) ⟨c.args.commitments[j].toArray⟩

def commitmentChecked (s : CPU) := execute Loop.commitments.guard s
def commitmentCopyStart (s : CPU) := execute commitmentArgs (commitmentChecked s)
def commitmentCopied (s : CPU) := copies (commitmentCopyStart s) 6
def commitmentStep (s : CPU) := execute Loop.commitments.back (commitmentCopied s)

theorem commit_guard {image : Image} {base : Addr} {c : Invocation image base} {s : CPU} {i : Nat}
    (state : CommitmentLoop c i s) (within : i ≤ c.args.commitments.size) :
    let t := commitmentChecked s
    t.pc = (if i = c.args.commitments.size then base + 302#64 else base + 264#64) ∧
      t.mem = s.mem ∧ ∀ r, t.reg r = s.reg r := by
  have bound := c.args.extent_lt c.geometry.shaLength
  change 72 + 48 * c.args.commitments.size + 2112 * c.args.entries.size < 2 ^ 64 at bound
  have mFit : c.args.commitments.size < 2 ^ 64 := by omega
  have iFit : i < 2 ^ 64 := by omega
  unfold commitmentChecked
  rw [guard_effect]
  have limit : s.reg (20 : Reg) = BitVec.ofNat 64 c.args.commitments.size := state.limit
  simp only [Loop.limit, limit, state.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mFit,
    Nat.mod_eq_of_lt iFit]
  refine ⟨?_, trivial, fun _ => rfl⟩
  by_cases finished : i = c.args.commitments.size
  · simp only [if_pos finished, if_pos (by omega : c.args.commitments.size ≤ i), state.pc, Loop.stop, Loop.head]
    rw [BitVec.add_assoc]
    rfl
  · simp only [if_neg finished, if_neg (by omega : ¬ c.args.commitments.size ≤ i), state.pc, Loop.head]
    rw [BitVec.add_assoc]
    rfl

structure CommitmentTurn {image : Image} {base : Addr} {c : Invocation image base}
    {s : CPU} {i : Nat} (loop : CommitmentLoop c i s) : Prop where
  next : CommitmentLoop c (i + 1) (commitmentStep s)
  guardPC : (commitmentChecked s).pc = base + 264#64
  setupPC : (commitmentCopyStart s).pc = base + 282#64
  copiedPC : (commitmentCopied s).pc = base + 298#64
  table : DataGrants commitmentArgs (commitmentChecked s)
  rights : CopyRights (commitmentCopyStart s) 6
  count : (commitmentCopyStart s).reg 15#5 = 48#64


private theorem back_displacement :
    BitVec.ofInt 64 ((Loop.commitments.head : Int) - (Loop.commitments.tailSite : Int)) = -38#64 := by
  decide +kernel

private theorem back_position (s : CPU) :
    (execute Loop.commitments.back s).pc = s.pc + (-38#64) := by
  rw [back_effect s .commitments, back_displacement]

private theorem back_memory (s : CPU) :
    (execute Loop.commitments.back s).mem = s.mem := by
  rw [back_effect s .commitments]
  rfl

theorem commitment_back_register (s : CPU) (r : Reg) (away : r ≠ 23#5) :
    (execute Loop.commitments.back s).reg r = s.reg r := by
  rw [back_effect s .commitments]
  simp only [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  by_cases zero : r = 0#5
  · simp [zero]
  · have neNat : r.toNat ≠ 23 := by
      intro eq
      apply away
      exact BitVec.eq_of_toNat_eq eq
    simp [zero, neNat, Vector.getElem_set, eq_comm]

theorem commitment_back_count (s : CPU) :
    (execute Loop.commitments.back s).reg 23#5 = s.reg 23#5 + 1#64 := by
  rw [back_effect s .commitments]
  simp (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem run_commitment {image : Image} {base : Addr} {c : Invocation image base} {s : CPU} {i : Nat}
    (loop : CommitmentLoop c i s) (inside : i < c.args.commitments.size) : CommitmentTurn loop := by
  let j : Fin c.args.commitments.size := ⟨i, inside⟩
  let guard := commitmentChecked s
  let copy := commitmentCopyStart s
  let after := commitmentCopied s
  let work := c.args.work (c.cpu.reg 12#5)
  have check := commit_guard loop (by omega)
  have guardPC : guard.pc = base + 264#64 := by rw [show guard.pc = _ from check.1, if_neg (by omega)]
  have view : MemoryView c guard.mem := check.2.1.symm ▸ loop.view
  obtain ⟨table, rights, source, dest, count⟩ := commit_ready view
    ((check.2.2 18#5).trans loop.request) j ((check.2.2 23#5).trans loop.index)
    ((check.2.2 22#5).trans loop.dest)
  have setup := commit_arguments guard
  have sourceCode : copy.reg 14#5 = (commitmentSource j).base + BitVec.ofNat 64 0 := by
    change _ = (commitmentSource j).base + 0#64
    rw [BitVec.add_zero]
    exact source
  have sourceData : ByteSpan c.cpu.mem ((commitmentSource j).base + BitVec.ofNat 64 0)
      ⟨c.args.commitments[j].toArray⟩ := by
    change ByteSpan c.cpu.mem ((commitmentSource j).base + 0#64) _
    rw [BitVec.add_zero]
    exact commitment_span j
  have sourceMem : commitmentSource j ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) :=
    List.mem_append_left _ (commitment_in j)
  have workMem : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by
    simp [work, exclusive]
  have width : (⟨c.args.commitments[j].toArray⟩ : ByteArray).size = 8 * 6 := by
    simp [ByteArray.size]
  have fits : commitmentOffset i + 8 * 6 ≤ work.bytes := by
    change _ ≤ workExtent _ _
    unfold commitmentOffset workExtent inputExtent
    omega
  have wValid := c.geometry.valid _ (List.mem_append_right _ workMem)
  have before : MemoryView c copy.mem := setup.2.2.2.2.symm ▸ view
  obtain ⟨afterView, latest, outside⟩ := copy_written before sourceMem workMem 0 (commitmentOffset i) 6
    (by change 48 ≤ 48; decide) fits sourceCode dest (by decide) (by decide) rights count _ width sourceData
  have progress := copy_prefix copy 6 6 (by decide) (by decide) (by decide) count rights.separate
  have setupPC : copy.pc = base + 282#64 := by
    rw [show copy.pc = guard.pc + 18#64 from setup.1, guardPC]
    bv_omega
  have copiedPC : after.pc = base + 298#64 := by
    rw [show after.pc = copy.pc + 16#64 from progress.pc, setupPC]
    bv_omega
  have tailPC : (commitmentStep s).pc = after.pc + (-38#64) :=
    back_position after
  have reg (r : Reg) (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) (h7 : r ≠ 7#5)
      (h14 : r ≠ 14#5) (h15 : r ≠ 15#5) (h22 : r ≠ 22#5) (h23 : r ≠ 23#5) :
      (commitmentStep s).reg r = s.reg r := by
    have eq : (commitmentStep s).reg r = after.reg r := commitment_back_register after r h23
    have progressed : after.reg r = copy.reg r := progress.preserved r h5 h22 h14 h15
    have initialized : copy.reg r = guard.reg r := commit_setup_register guard r h6 h7 h14 h15
    have checked : guard.reg r = s.reg r := check.2.2 r
    exact eq.trans (progressed.trans (initialized.trans checked))
  have unchanged : (commitmentStep s).mem = after.mem := back_memory after
  refine ⟨⟨unchanged.symm ▸ afterView, ?_, ?_, (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.limit,
      (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.count,
      ?_, (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.request,
      (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.result,
      (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.work,
      (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.stack,
      ?_⟩, guardPC, setupPC, copiedPC, table, rights, count⟩
  · rw [tailPC, copiedPC, BitVec.add_assoc]
    rfl
  · have increment : (commitmentStep s).reg 23#5 = after.reg 23#5 + 1#64 := commitment_back_count after
    rw [increment,
      show after.reg 23#5 = copy.reg 23#5 from progress.preserved _ (by decide) (by decide) (by decide) (by decide),
      show copy.reg 23#5 = guard.reg 23#5 from commit_setup_register guard _ (by decide) (by decide) (by decide) (by decide),
      show guard.reg 23#5 = s.reg 23#5 from check.2.2 _, loop.index, BitVec.ofNat_add]
  · have steady : (commitmentStep s).reg 22#5 = after.reg 22#5 := commitment_back_register after _ (by decide)
    rw [steady, show after.reg 22#5 = copy.reg 22#5 + BitVec.ofNat 64 (8 * 6) from progress.dest,
      show copy.reg 22#5 = commitmentDest c i from dest, commitmentDest, commitmentDest,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · rw [unchanged]
    intro k earlier
    by_cases last : k.val = i
    · have same : k = j := Fin.eq_of_val_eq last
      subst k
      exact latest
    · have valid := regionSlice_valid work (commitmentOffset k.val) 48 wValid (by
        unfold commitmentOffset at fits ⊢
        omega)
      have disjoint := regionSlices_disjoint work (commitmentOffset k.val) 48 (commitmentOffset i) 48 wValid
        (by unfold commitmentOffset; omega) fits
      intro octet
      have byte : octet.val < 48 := by simpa only [ByteArray.size, Vector.size_toArray] using octet.isLt
      have atRow := caller_region_contains_offset _ valid octet.val byte
      have preserved := outside _ (fun hit => disjoint _ ⟨atRow, hit⟩)
      have original := congrArg (fun m : Arm64.Memory =>
        m.cells (commitmentDest c k.val + BitVec.ofNat 64 octet.val)) (setup.2.2.2.2.trans check.2.1)
      exact (read8_of_cell _ (preserved.trans original)).trans (loop.rows k (by omega) octet)
theorem commitment_round_frame {image : Image} {base : Addr} {c : Invocation image base}
    {s : CPU} {i : Nat} (loop : CommitmentLoop c i s) (inside : i < c.args.commitments.size)
    (p : Addr) (away : ¬(regionSlice (c.args.work (c.cpu.reg 12#5)) (commitmentOffset i) 48).Contains p) :
    (commitmentStep s).mem.cells p = s.mem.cells p := by
  let guard := commitmentChecked s
  let copy := commitmentCopyStart s
  let post := commitmentCopied s
  let work := c.args.work (c.cpu.reg 12#5)
  have g := commit_guard loop (by omega)
  have turn := run_commitment loop inside
  have prep := commit_arguments guard
  have dest : copy.reg 22#5 = commitmentDest c i := (prep.2.2.2.1.trans (g.2.2 _)).trans loop.dest
  have same : copy.mem = s.mem := prep.2.2.2.2.trans g.2.1
  have moved := copy_prefix copy 6 6 (by decide) (by decide) (by decide) turn.count turn.rights.separate
  have back : (commitmentStep s).mem = post.mem := back_memory post
  have split : post.mem = _ := moved.memory
  have wm : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [work, exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ wm)
  have extent : commitmentOffset i + 48 ≤ work.bytes := by
    change _ ≤ workExtent _ _
    unfold commitmentOffset workExtent inputExtent
    omega
  have slice := regionSlice_valid work (commitmentOffset i) 48 valid extent
  have delta := Crypto.ARM64.Imported.caller_outside_delta _ slice p away
  have distance : 8 * 6 ≤ (p - copy.reg 22#5).toNat := by rw [dest]; exact delta
  rw [back, split, Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 6 _ distance, same]

def commitmentRoundOps : List Crypto.Poly1305.RISCV64.Op :=
  Loop.commitments.guard ++ commitmentArgs ++ copyRounds 6 ++ Loop.commitments.back

theorem replay_commitment {image : Image} {base : Addr} {c : Invocation image base} {s : CPU} {i : Nat}
    (loop : CommitmentLoop c i s) (inside : i < c.args.commitments.size)
    (code : loaded image.chunks base s) (exec : CodeGrants image.chunks base s) :
    ∃ observed, Replay image.chunks base s commitmentRoundOps observed (commitmentStep s) := by
  have turn := run_commitment loop inside
  have guard : DataGrants Loop.commitments.guard s := by
    apply data_grants_of_events
    simp [Loop.guard, Crypto.Poly1305.RISCV64.dataEvents, scalar, liftInstruction,
      Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]
  obtain ⟨gobs, g⟩ := fragment_replay (exact_control image .commitments).1 loop.pc code exec guard
  obtain ⟨gcode, gexec⟩ := g.keeps_code code exec
  obtain ⟨sobs, setup⟩ := fragment_replay (exact_arguments image).1 turn.guardPC gcode gexec turn.table
  obtain ⟨scode, sexec⟩ := setup.keeps_code gcode gexec
  obtain ⟨cobs, copy⟩ := copy_replayed (by simp [copyStarts] : 282 ∈ copyStarts)
    turn.setupPC scode sexec 6 (by decide) (by decide) turn.count turn.rights 6 (by decide)
  obtain ⟨ccode, cexec⟩ := copy.keeps_code scode sexec
  have tail : DataGrants Loop.commitments.back (commitmentCopied s) := by
    apply data_grants_of_events
    simp [Loop.back, Crypto.Poly1305.RISCV64.dataEvents, scalar, liftInstruction,
      Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]
  obtain ⟨tobs, back⟩ := fragment_replay (exact_control image .commitments).2 turn.copiedPC ccode cexec tail
  exact ⟨_, g.append (setup.append (copy.append back))⟩

def commitmentLoopOps : Nat → List Crypto.Poly1305.RISCV64.Op
  | 0 => []
  | n + 1 => commitmentLoopOps n ++ commitmentRoundOps

theorem replay_commitments {image : Image} {base : Addr} {c : Invocation image base} {s : CPU} {i : Nat}
    (loop : CommitmentLoop c i s) (code : loaded image.chunks base s) (exec : CodeGrants image.chunks base s)
    (rounds : Nat) (within : i + rounds ≤ c.args.commitments.size) :
    ∃ out obs, Replay image.chunks base s (commitmentLoopOps rounds) obs out ∧
      CommitmentLoop c (i + rounds) out ∧
      ∀ p, (∀ j, i ≤ j → j < i + rounds →
        ¬(regionSlice (c.args.work (c.cpu.reg 12#5)) (commitmentOffset j) 48).Contains p) →
        out.mem.cells p = s.mem.cells p := by
  induction rounds with
  | zero => exact ⟨s, [], .nil s, loop, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨middle, frontObs, front, state, keep⟩ := ih (by omega)
    have inside : i + n < c.args.commitments.size := by omega
    obtain ⟨middleCode, middleExec⟩ := front.keeps_code code exec
    obtain ⟨tailObs, tail⟩ := replay_commitment state inside middleCode middleExec
    have turn := run_commitment state inside
    refine ⟨commitmentStep middle, frontObs ++ tailObs, front.append tail, turn.next, ?_⟩
    intro p avoid
    exact (commitment_round_frame state inside p (avoid (i + n) (by omega) (by omega))).trans
      (keep p (fun j lo hi => avoid j lo (by omega)))

theorem commitment_exit {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (loop : CommitmentLoop c c.args.commitments.size s) (code : loaded image.chunks base s)
    (exec : CodeGrants image.chunks base s) :
    ∃ observed, Replay image.chunks base s Loop.commitments.guard observed (commitmentChecked s) ∧
      (commitmentChecked s).pc = base + 302#64 ∧ (commitmentChecked s).mem = s.mem ∧
        ∀ r, (commitmentChecked s).reg r = s.reg r := by
  have guard : DataGrants Loop.commitments.guard s := by
    apply data_grants_of_events
    simp [Loop.guard, Crypto.Poly1305.RISCV64.dataEvents, scalar, liftInstruction,
      Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]
  obtain ⟨observed, run⟩ := fragment_replay (exact_control image .commitments).1 loop.pc code exec guard
  exact ⟨observed, run, by simpa only [if_pos rfl] using commit_guard loop (Nat.le_refl _)⟩

end Crypto.Kzg.CellChallenge.RISCV64
