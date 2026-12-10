import Proofs.BlsFpSqrt.ARMStandardSquared

namespace Crypto.BlsFpSqrt.ARM64.Standard

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpSqrt.ARM64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append Replay)
open Crypto.BlsFpNeg.ARM64 (readWords)

private theorem branch_code : statusBranch = [.bCond .NE 72#64] := by decide +kernel

private theorem branch_active (s : State) :
    (execute (.bCond .NE 72#64) s).status = s.status := by
  unfold execute
  simp only [execInstWithSvc]
  split <;> rfl

private theorem replay_linear_offset {image : Program} {s t : State} {ops : List Instr}
    {events : List InstructionObservation} (path : Replay image s ops events t)
    (all : ops.all Crypto.Poly1305.ARM64.sequential = true) :
    t.pc = s.pc + BitVec.ofNat 64 (4 * ops.length) := by
  induction path with
  | nil => simp
  | @step s t op rest events live declared fetched later ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all
    have delta := Crypto.Poly1305.ARM64.linear_pc op all.1 s later.running
    change (execute op s).pc = _ at delta
    rw [ih all.2, delta, List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm (4#64)]

private theorem compare_offset {image : Program} {s t : State}
    {events : List InstructionObservation} (path : Replay image s compare events t) :
    t.pc = s.pc + 88#64 := by
  have linear : compare.all Crypto.Poly1305.ARM64.sequential = true := by decide +kernel
  have size : 4 * compare.length = 88 := by decide +kernel
  simpa only [size] using (replay_linear_offset path linear)

structure DecisionTrace {base : Address} (s : State) (trace : List InstructionObservation) : Prop where
  observed : ∃ early, Replay (imageAt base .sqrt) s compare early (runDecoded compare s) ∧
    trace = early ++ [instructionObservation (.bCond .NE 72#64) (runDecoded compare s)]
  branchState : execute (.bCond .NE 72#64) (runDecoded compare s) = chosen s

theorem decision_detailed {base : Address} {s : State}
    (site : s.pc = base + 72#64) (loaded : (imageAt base .sqrt).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (live : s.status = .Running)
    (left : ReadPairs s.mem (s.sp + 48#64) 3)
    (right : ReadPairs s.mem (s.readReg64 .x20) 3) :
    ∃ trace, LinkedExecution (imageAt base) s trace (chosen s) ∧ StatusChosen s (chosen s) ∧
      DecisionTrace (base := base) s trace := by
  obtain ⟨recomputed, facts⟩ := comparison s aligned left right
  have finished : (chosen s).status = .Running := facts.live.trans live
  have after : execute (.bCond .NE 72#64) (runDecoded compare s) = chosen s := by
    rw [branch_code, run_append] at recomputed
    exact recomputed
  have inCompare : (runDecoded compare s).status = .Running := by
    rw [← after, branch_active] at finished
    exact finished
  obtain ⟨scanEvents, linear, scanned⟩ := wrapper_fragment fragments_checked.2.2.1 site loaded inCompare
  have atBranch : (runDecoded compare s).pc = base + BitVec.ofNat 64 160 := by
    rw [compare_offset linear, site, BitVec.add_assoc]
    rfl
  have branch := wrapper_step (.localStep (by decide +kernel)) atBranch (by decide)
    calls_checked.2.2 (scanned.keeps_code loaded) inCompare
    (by rw [after]; exact facts.live.trans live)
  rw [after] at branch
  exact ⟨_, scanned.append branch, facts, ⟨⟨_, linear, rfl⟩, after⟩⟩

theorem decision_path {base : Address} {s : State}
    (site : s.pc = base + 72#64) (loaded : (imageAt base .sqrt).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (live : s.status = .Running)
    (left : ReadPairs s.mem (s.sp + 48#64) 3)
    (right : ReadPairs s.mem (s.readReg64 .x20) 3) :
    ∃ trace, LinkedExecution (imageAt base) s trace (chosen s) ∧ StatusChosen s (chosen s) := by
  obtain ⟨e, path, result, _⟩ := decision_detailed site loaded aligned live left right
  exact ⟨e, path, result⟩


end Crypto.BlsFpSqrt.ARM64.Standard
