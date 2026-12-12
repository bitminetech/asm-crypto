import Proofs.KzgBitReversal.RISCV64ScanReplay

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute Replay loaded CodeGrants fragment_replay)
open Crypto.X25519.Add.RISCV64 (execute_append)

private theorem guard_regs (s : CPU) (r : Reg) :
    (execute [zeroSize] s).reg r = s.reg r := by
  have same : (execute [zeroSize] s).regs = s.regs := (zero_size_effect s).2.1
  simp only [Crypto.RISCV64.CPU.reg, same]

private theorem prepared_regs (s : CPU) (r : Reg) (h : r ≠ 5#5 ∧ r ≠ 6#5) :
    (execute setupLog s).reg r = s.reg r :=
  list_register_frame setupLog s r [5#5, 6#5] (by decide +kernel) (by simpa [h.1, h.2])

private theorem index_regs (s : CPU) (r : Reg) (h : r ≠ 13#5 ∧ r ≠ 14#5) :
    (execute setupIndex s).reg r = s.reg r :=
  list_register_frame setupIndex s r [13#5, 14#5] (by decide +kernel) (by simpa [h.1, h.2])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem invocation_replay {base : Addr} (bits stride : Nat) (s : CPU)
    (atEntry : s.pc = base + 4#64) (image : loaded riscvInstructions base s)
    (executable : CodeGrants riscvInstructions base s) (bitsFit : bits < 64) (strideFit : stride < 2 ^ 64)
    (multiple : stride % 16 = 0) (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (size : s.reg 12#5 = BitVec.ofNat 64 stride) (length : s.reg 11#5 = BitVec.ofNat 64 (2 ^ bits))
    (allowed : ArenaGrants (s.reg 10#5) bits stride s.mem) :
    ∃ events, Replay riscvInstructions base s (invocationCode bits stride) events
      (execute (invocationCode bits stride) s) := by
  have start : s.pc = base + BitVec.ofNat 64 4 := atEntry
  let checked := execute [zeroSize] s
  obtain ⟨_, guard⟩ := fragment_replay zero_checked start image executable (zero_without_data s)
  obtain ⟨guardImage, guardExec⟩ := guard.keeps_code image executable
  obtain ⟨guardPC, _, guardMem⟩ := zero_size_effect s
  change checked.pc = (if s.reg 12#5 = 0#64 then s.pc + 98 else s.pc + 2) at guardPC
  by_cases empty : stride = 0
  · subst stride
    have guardAtReturn : checked.pc = base + 102#64 := by
      change s.reg 12#5 = 0#64 at size
      rw [guardPC, if_pos size, atEntry, BitVec.add_assoc]
      rfl
    obtain ⟨_, last⟩ := fragment_replay return_checked guardAtReturn guardImage guardExec
      (return_without_data checked)
    rw [invocationCode, if_pos rfl, List.append_nil, execute_append]
    exact ⟨_, guard.append last⟩
  · have nonzero : s.reg 12#5 ≠ 0#64 := by
      rw [size]
      intro zero
      have h := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt strideFit, BitVec.toNat_zero] at h
      exact empty h
    let prepared := execute setupLog checked
    have atSetup : checked.pc = base + 6#64 := by rw [guardPC, if_neg nonzero, atEntry, BitVec.add_assoc]; rfl
    obtain ⟨_, setup⟩ := fragment_replay setup_log_checked atSetup guardImage guardExec
      (setup_log_without_data checked)
    obtain ⟨setupImage, setupExec⟩ := setup.keeps_code guardImage guardExec
    obtain ⟨setupPC, zero, source, setupMem⟩ := setup_log checked
    have logPC : prepared.pc = base + 10#64 := by rw [setupPC, atSetup, BitVec.add_assoc]; rfl
    have pending : prepared.reg 6#5 = BitVec.ofNat 64 (2 ^ bits) :=
      source.trans ((guard_regs s 11#5).trans length)
    obtain ⟨_, log⟩ := log_replay bits prepared logPC setupImage setupExec bitsFit pending
    obtain ⟨logImage, logExec⟩ := log.keeps_code setupImage setupExec
    let logged := runLog bits prepared
    have effect := log_loop bits prepared bitsFit pending
    have atIndex : logged.pc = base + 22#64 := by rw [effect.pc, logPC, BitVec.add_assoc]; rfl
    obtain ⟨_, index⟩ := fragment_replay setup_index_checked atIndex logImage logExec
      (setup_index_without_data logged)
    obtain ⟨indexImage, indexExec⟩ := index.keeps_code logImage logExec
    let ready := execute setupIndex logged
    obtain ⟨indexPC, count, initialIndex, indexMem⟩ := setup_index logged
    have actualCount : ready.reg 13#5 = BitVec.ofNat 64 bits := by
      rw [count, effect.value, zero, BitVec.zero_add]
    have saved (r : Reg) (other : r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 13#5 ∧ r ≠ 14#5) :
        ready.reg r = s.reg r :=
      (index_regs logged r other.2.2).trans
        ((log_register_frame bits prepared r ⟨other.1, other.2.1⟩).trans
          ((prepared_regs checked r ⟨other.1, other.2.1⟩).trans (guard_regs s r)))
    have memory : ready.mem = s.mem := indexMem.trans (effect.memory.trans (setupMem.trans guardMem))
    have boot : ScanReady bits stride 0 ready :=
      ⟨initialIndex, (saved 12#5 (by decide)).trans size, actualCount, (saved 11#5 (by decide)).trans length⟩
    have permitted : ArenaGrants (ready.reg 10#5) bits stride ready.mem := by
      rw [saved 10#5 (by decide), memory]
      exact allowed
    have nonzeroCount : 2 ^ bits ≠ 0 := by positivity
    have scanPC : ready.pc = base + (if 2 ^ bits = 0 then 102#64 else 26#64) := by
      rw [indexPC, atIndex, if_neg nonzeroCount, BitVec.add_assoc]
      rfl
    obtain ⟨_, scan⟩ := scan_replay (2 ^ bits) 0 ready scanPC indexImage indexExec bitsFit
      strideFit (Nat.pos_of_ne_zero empty) multiple extent (Nat.zero_add _) boot permitted
    obtain ⟨scanImage, scanExec⟩ := scan.keeps_code indexImage indexExec
    let finished := execute (scanCode bits stride (2 ^ bits) 0) ready
    have result := scan_effect (2 ^ bits) 0 ready bitsFit strideFit (Nat.pos_of_ne_zero empty) multiple
      extent (Nat.zero_add _) boot _ (prefix_empty _)
    have atReturn : finished.pc = base + 102#64 := by
      rw [result.pc, if_neg nonzeroCount, scanPC, if_neg nonzeroCount, BitVec.add_assoc]
      rfl
    obtain ⟨_, last⟩ := fragment_replay return_checked atReturn scanImage scanExec
      (return_without_data finished)
    rw [invocationCode, if_neg empty, execute_append, execute_append, execute_append, execute_append,
      execute_append, execute_loop_code]
    exact ⟨_, (guard.append (((setup.append log).append index).append scan)).append last⟩

end Crypto.KzgBitReversal.RISCV64
