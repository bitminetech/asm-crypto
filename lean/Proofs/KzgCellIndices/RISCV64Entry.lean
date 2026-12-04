import Proofs.KzgCellIndices.RISCV64Native

namespace Crypto.KzgCellIndices.RISCV64

open Crypto.RISCV64
open Crypto.Reference.KzgCellIndices
open Crypto.Poly1305.RISCV64 (Replay loaded CodeGrants checkFragment fragment_replay)

private theorem entry_empty_state (s : CPU) (zero : s.reg 11#5 = 0#64) :
    run [entry] s = {s with pc := s.pc + 20#64} := by
  simp [run, entry, Instruction.step, Branch.taken, zero, show s.reg 0#5 = 0#64 from reg_zero s]

private theorem entry_nonempty_state (s : CPU) (nonzero : s.reg 11#5 ≠ 0#64) :
    run [entry] s = s.advance 2 := by
  simp [run, entry, Instruction.step, Branch.taken, nonzero, show s.reg 0#5 = 0#64 from reg_zero s]

private theorem limit_state (s : CPU) :
    run [limit] s = (s.advance 4).put 6#5 128#64 := by
  simp [run, limit, Instruction.step, show s.reg 0#5 = 0#64 from reg_zero s]

theorem native {base : Addr} (s : CPU) (n : Nat)
    (pc : s.pc = base) (fits : n < 2 ^ 64) (count : s.reg 11 = BitVec.ofNat 64 n)
    (imageLoaded : loaded instructions base s) (grants : CodeGrants instructions base s)
    (reads : ∀ j < n, let address := s.reg 10 + BitVec.ofNat 64 (8 * j)
       address.toNat % 8 = 0 ∧ s.mem.canRead address 8 = true) :
    let indices := inputs s.mem.read64 (s.reg 10) n
    ∃ events, Replay instructions base s ((invocationCode indices).map wrap) events
      (run (invocationCode indices) s) := by
  have entryCode : checkFragment instructions 0 ([entry].map wrap) = true := fragments_checked.1
  obtain ⟨labels, front⟩ := fragment_replay entryCode (by simpa using pc) imageLoaded grants (by exact ⟨rfl, trivial⟩)
  rw [wrap_execute] at front
  cases n with
  | zero =>
      have zero : s.reg 11#5 = 0#64 := count
      rw [entry_empty_state s zero] at front
      let after : CPU := {s with pc := base + 20#64}
      have state : ({s with pc := s.pc + 20#64} : CPU) = after := by rw [pc]
      rw [state] at front
      have loadedAfter : loaded instructions base after := imageLoaded
      have grantsAfter : CodeGrants instructions base after := ⟨grants.align, grants.executable⟩
      have retCode : checkFragment instructions 20 ((returnCode .ok).map wrap) = true :=
        fragments_checked.2.2.2.2.1
      obtain ⟨events, back⟩ := fragment_replay retCode (by rfl) loadedAfter grantsAfter (by exact ⟨rfl, rfl, trivial⟩)
      rw [wrap_execute] at back
      have joined := front.append back
      change ∃ observed, Replay instructions base s ((entry :: returnCode .ok).map wrap) observed
        (run (entry :: returnCode .ok) s)
      refine ⟨labels ++ events, ?_⟩
      rw [show entry :: returnCode .ok = [entry] ++ returnCode .ok from rfl, List.map_append, run_append]
      rw [entry_empty_state s zero, state]
      exact joined
  | succ n =>
      have nonzero : s.reg 11#5 ≠ 0#64 := by rw [show s.reg 11#5 = _ from count]; exact (count_successor n fits).2.1
      rw [entry_nonempty_state s nonzero] at front
      have limitCode : checkFragment instructions 2 ([limit].map wrap) = true := fragments_checked.2.1
      have afterPC : (s.advance 2).pc = base + BitVec.ofNat 64 2 := by simp [pc]
      obtain ⟨limitEvents, installed⟩ := fragment_replay limitCode afterPC
        (show loaded instructions base (s.advance 2) from imageLoaded)
        (show CodeGrants instructions base (s.advance 2) from ⟨grants.align, grants.executable⟩) (by exact ⟨rfl, trivial⟩)
      rw [wrap_execute, limit_state] at installed
      let prepared := ((s.advance 2).advance 4).put 6#5 128#64
      have preparedSite : prepared.pc = base + (if n + 1 = 0 then 20 else 6) := by
        simp [prepared, pc, BitVec.add_assoc]
      have preparedCount : prepared.reg 11 = BitVec.ofNat 64 (n + 1) := by simpa [prepared] using count
      have preparedLimit : prepared.reg 6 = 128 := by simp [prepared]
      have ptr : prepared.reg 10 = s.reg 10 := by simp [prepared]
      have preparedReads : ∀ j < n + 1, let address := prepared.reg 10 + BitVec.ofNat 64 (8 * j)
          address.toNat % 8 = 0 ∧ prepared.mem.canRead address 8 = true := by
        simpa only [ptr, prepared, memory_put, memory_advance] using reads
      obtain ⟨events, loop⟩ := scan_replay (n + 1) prepared preparedSite fits preparedCount preparedLimit
        (show loaded instructions base prepared from imageLoaded)
        (show CodeGrants instructions base prepared from ⟨grants.align, grants.executable⟩) preparedReads
      have same : inputs prepared.mem.read64 (prepared.reg 10) (n + 1) =
          inputs s.mem.read64 (s.reg 10) (n + 1) := by rw [ptr]; rfl
      simp only [same] at loop
      have notEmpty : (inputs s.mem.read64 (s.reg 10) (n + 1)).isEmpty = false := by
        rw [inputs_succ]
        rfl
      dsimp only
      simp only [invocationCode, notEmpty, Bool.false_eq_true, if_false]
      let body := scanCode (inputs s.mem.read64 (s.reg 10) (n + 1))
      change ∃ observed, Replay instructions base s ((entry :: limit :: body).map wrap) observed
        (run (entry :: limit :: body) s)
      refine ⟨labels ++ (limitEvents ++ events), ?_⟩
      rw [show entry :: limit :: body = [entry] ++ ([limit] ++ body) from rfl,
        List.map_append, List.map_append, run_append, run_append, entry_nonempty_state s nonzero, limit_state]
      exact front.append (installed.append loop)

theorem native_outcome (s : CPU) (n : Nat) (fits : n < 2 ^ 64)
    (count : s.reg 11 = BitVec.ofNat 64 n) :
    let indices := inputs s.mem.read64 (s.reg 10) n
    Outcome s (run (invocationCode indices) s) (check indices) := by
  cases n with
  | zero =>
      change Outcome s (run ([entry] ++ returnCode .ok) s) .ok
      rw [run_append, entry_empty_state s count]
      refine (finish_outcome _ .ok).prepend rfl rfl ?_
      intros
      rfl
  | succ n =>
      have nonzero : s.reg 11#5 ≠ 0#64 := by rw [show s.reg 11#5 = _ from count]; exact (count_successor n fits).2.1
      let after := ((s.advance 2).advance 4).put 6#5 128#64
      have afterCount : after.reg 11 = BitVec.ofNat 64 (n + 1) := by simpa [after] using count
      have afterLimit : after.reg 6 = 128 := by simp [after]
      have inputsEqual : inputs after.mem.read64 (after.reg 10) (n + 1) =
          inputs s.mem.read64 (s.reg 10) (n + 1) := by simp [after]
      have status := scan_outcome (n + 1) after fits afterCount afterLimit
      simp only [inputsEqual] at status
      have notEmpty : (inputs s.mem.read64 (s.reg 10) (n + 1)).isEmpty = false := by
        rw [inputs_succ]
        rfl
      dsimp only
      simp only [invocationCode, notEmpty, Bool.false_eq_true, if_false]
      change Outcome s (run ([entry] ++ ([limit] ++ scanCode (inputs s.mem.read64 (s.reg 10) (n + 1)))) s) _
      rw [run_append, run_append, entry_nonempty_state s nonzero, limit_state]
      apply status.prepend (s := s) (by simp [after]) rfl
      intro r _ h6 _ _
      by_cases zero : r = 0#5 <;> simp [after, zero, h6, show s.reg 0#5 = 0#64 from reg_zero s]

end Crypto.KzgCellIndices.RISCV64
