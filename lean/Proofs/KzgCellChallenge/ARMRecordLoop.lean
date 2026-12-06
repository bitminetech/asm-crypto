import Proofs.KzgCellChallenge.ARMRecordReplay

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (Reg State)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset)

def allRecords {image : Image} {base : Word} (c : Invocation image base) : Region :=
  regionSlice (c.args.work (c.cpu.readReg64 .x2)) (recordOffset c.args 0) (2112 * c.args.entries.size)

structure RecordLoop {image : Image} {base : Word} (c : Invocation image base) (seed : State)
    (i : Nat) (s : State) : Prop where
  pc : s.pc = base + 184#64
  result : s.readReg64 .x19 = c.cpu.readReg64 .x0
  request : s.readReg64 .x20 = c.request.base
  work : s.readReg64 .x21 = c.cpu.readReg64 .x2
  count : s.readReg64 .x23 = BitVec.ofNat 64 c.args.entries.size
  cursor : s.readReg64 .x24 = recordDest c i
  index : s.readReg64 .x25 = BitVec.ofNat 64 i
  stack : s.sp = c.cpu.sp - 96#64
  running : s.status = .Running
  view : SharedView c s
  rows : ∀ j : Fin c.args.entries.size, j.val < i →
    ByteSpan s.mem (recordDest c j.val) (encodeEntry c.args.entries[j])
  frame : ∀ p, ¬(allRecords c).Contains p → s.mem.cells p = seed.mem.cells p

theorem records_start {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (prior : CommitmentLoop c c.args.commitments.size s) :
    let guard := runDecoded (test .commitments) s
    let out := runDecoded (RecordFragment.ops .begin) guard
    RecordLoop c s 0 out := by
  let guard := runDecoded (test .commitments) s
  obtain ⟨pc, mem, regs, sp, live⟩ := commitments_exit prior
  have reset := initialize_record_loop guard
  have keep (r : Reg) : guard.readReg64 r = s.readReg64 r := by
    simp only [guard, Arm64.State.readReg64, regs, sp]
  have still := reset.2.2.2.2.2
  have unchanged := reset.2.2.1.trans mem
  refine ⟨?_, (still _ (by decide)).trans ((keep _).trans prior.result),
    (still _ (by decide)).trans ((keep _).trans prior.request),
    (still _ (by decide)).trans ((keep _).trans prior.work),
    (still _ (by decide)).trans ((keep _).trans prior.cells),
    (still _ (by decide)).trans ((keep _).trans prior.cursor), reset.2.1,
    reset.2.2.2.1.trans (sp.trans prior.stack), reset.2.2.2.2.1.trans (live.trans prior.running),
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [reset.1, pc]
    bv_omega
  · intro p
    rw [unchanged]
    exact prior.view.permissions p
  · intro p held
    rw [unchanged]
    exact prior.view.cells p held
  · intro p n allowed
    rw [unchanged]
    exact prior.view.readable p n allowed
  · intro j impossible
    omega
  · intro p _
    exact congrArg (fun m : Arm64.Memory => m.cells p) unchanged

def recordTurn (s : State) : State := afterRecord (runDecoded (test .cells) s)

def recordTurns (s : State) : Nat → State
  | 0 => s
  | n + 1 => recordTurn (recordTurns s n)

theorem record_checked_guard {image : Image} {base : Word} {c : Invocation image base}
    {i : Nat} {seed s : State} (state : RecordLoop c seed i s) (within : i ≤ c.args.entries.size) :
    let t := runDecoded (test .cells) s
    t.pc = (if i = c.args.entries.size then base + 296#64 else base + 192#64) ∧
      t.mem = s.mem ∧ t.regs = s.regs ∧ t.sp = s.sp ∧ t.status = s.status := by
  have result := loop_test .cells s
  have width := c.args.extent_lt c.geometry.shaLength
  change 72 + 48 * c.args.commitments.size + 2112 * c.args.entries.size < 2 ^ 64 at width
  have nFit : c.args.entries.size < 2 ^ 64 := by omega
  have iFit : i < 2 ^ 64 := by omega
  refine ⟨?_, result.2⟩
  rw [result.1]
  simp only [Loop.limit, state.count, state.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFit,
    Nat.mod_eq_of_lt iFit, Loop.stopOffset, Loop.testOffset, state.pc]
  by_cases done : i = c.args.entries.size
  · rw [if_pos done, if_pos (by omega : c.args.entries.size ≤ i)]
    bv_omega
  · rw [if_neg done, if_neg (by omega : ¬ c.args.entries.size ≤ i)]
    bv_omega

theorem record_guard_ready {image : Image} {base : Word} {c : Invocation image base}
    {i : Fin c.args.entries.size} {seed s : State} (loop : RecordLoop c seed i.val s) :
    RecordReady c i (runDecoded (test .cells) s) := by
  have guard := record_checked_guard loop (by have := i.isLt; omega)
  let t := runDecoded (test .cells) s
  have keep (r : Reg) : t.readReg64 r = s.readReg64 r := by
    simp only [t, Arm64.State.readReg64, guard.2.2.1, guard.2.2.2.1]
  refine ⟨⟨?_, ?_, ?_⟩, (keep _).trans loop.request, (keep _).trans loop.index, (keep _).trans loop.cursor⟩
  · intro p
    rw [guard.2.1]
    exact loop.view.permissions p
  · intro p held
    rw [guard.2.1]
    exact loop.view.cells p held
  · intro p n allowed
    rw [guard.2.1]
    exact loop.view.readable p n allowed

attribute [local irreducible] copyBlocks

set_option maxRecDepth 8192 in
theorem records_step {image : Image} {base : Word} {c : Invocation image base}
    {i : Nat} {seed s : State} (loop : RecordLoop c seed i s) (within : i < c.args.entries.size) :
    RecordLoop c seed (i + 1) (recordTurn s) := by
  let row : Fin c.args.entries.size := ⟨i, within⟩
  let mid := runDecoded (test .cells) s
  have guard := record_checked_guard loop (by omega)
  have ready := record_guard_ready (i := row) loop
  have effect := complete_record ready
  change RecordLoop c seed (i + 1) (afterRecord mid)
  have keep (r : Reg) : mid.readReg64 r = s.readReg64 r := by
    simp only [mid, Arm64.State.readReg64, guard.2.2.1, guard.2.2.2.1]
  have unchanged (r : Reg) (h9 : r ≠ .x9) (h10 : r ≠ .x10) (h11 : r ≠ .x11)
      (h12 : r ≠ .x12) (h24 : r ≠ .x24) (h25 : r ≠ .x25) :=
    (effect.result r h9 h10 h11 h12 h24 h25).trans (keep r)
  refine ⟨?_, (unchanged _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.result,
    (unchanged _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.request,
    (unchanged _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.work,
    (unchanged _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.count,
    effect.cursor, effect.index, effect.stack.trans (guard.2.2.2.1.trans loop.stack),
    effect.live.trans (guard.2.2.2.2.trans loop.running), effect.view, ?_, ?_⟩
  · rw [effect.pc, show mid.pc = _ from guard.1, if_neg (by omega)]
    bv_omega
  · intro j older
    by_cases finished : j.val = i
    · have same : j = row := Fin.eq_of_val_eq finished
      subst j
      exact effect.record
    · have past := loop.rows j (by omega)
      apply span_before c (off := recordOffset c.args j.val) (written := recordOffset c.args i) (length := 2112)
        (by rw [encodeEntry_size]; unfold recordOffset; omega) (record_fits _ _ within) effect.frame
      rw [guard.2.1]
      exact past
  · intro p away
    have fits : recordOffset c.args 0 + 2112 * c.args.entries.size ≤ workExtent c.args.commitments.size c.args.entries.size := by
      unfold recordOffset workExtent inputExtent
      omega
    have outside : ¬(recordRegion c i).Contains p := fun hit =>
      away (regionSlice_subset _ _ _ _ _ (work_valid c)
        (by change recordOffset c.args 0 ≤ recordOffset c.args i; unfold recordOffset; omega)
        (by change recordOffset c.args i + 2112 ≤ recordOffset c.args 0 + 2112 * c.args.entries.size
            unfold recordOffset
            omega) fits p hit)
    exact (effect.frame p outside).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) guard.2.1).trans (loop.frame p away))

def recordLoopEvents (s : State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 =>
    let prev := recordTurns s n
    recordLoopEvents s n ++ decodedEvents (test .cells) prev ++
      recordBodyEvents (runDecoded (test .cells) prev)

set_option maxRecDepth 8192 in
theorem records_path {image : Image} {base : Word} {c : Invocation image base}
    {seed s : State} (initial : RecordLoop c seed 0 s) (loaded : (text image base .wrapper).CodeLoaded s.mem)
    (i : Nat) (within : i ≤ c.args.entries.size) :
    ∃ events, LinkedExecution (text image base) s events (recordTurns s i) ∧
      RecordLoop c seed i (recordTurns s i) ∧ (text image base .wrapper).CodeLoaded (recordTurns s i).mem ∧
      events = recordLoopEvents s i := by
  induction i with
  | zero => exact ⟨[], .nil s initial.running, initial, loaded, rfl⟩
  | succ n ih =>
    obtain ⟨trace, front, prev, keep, priorEvents⟩ := ih (by omega)
    let before := recordTurns s n
    let w := runDecoded (test .cells) before
    have check := record_checked_guard prev (by omega)
    have alive := check.2.2.2.2.trans prev.running
    obtain ⟨branch, guard, code, branchEvents⟩ := record_replay .guard before prev.pc keep alive
    have pc : w.pc = base + 192#64 := by
      rw [show w.pc = _ from check.1, if_neg (by omega)]
    obtain ⟨step, body, rest, bodyEvents⟩ := record_body_path (record_guard_ready (i := ⟨n, by omega⟩) prev) pc code alive
    exact ⟨trace ++ branch ++ step, (front.append guard).append body, records_step prev (by omega), rest, by rw [priorEvents, branchEvents, bodyEvents]; rfl⟩

end Crypto.Kzg.CellChallenge.ARM64
