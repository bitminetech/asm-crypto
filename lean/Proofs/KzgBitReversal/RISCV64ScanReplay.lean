import Proofs.KzgBitReversal.RISCV64VisitReplay

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute Replay loaded CodeGrants fragment_replay)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem scan_replay {base : Addr} {bits stride : Nat} (n i : Nat) (s : CPU)
    (location : s.pc = base + (if n = 0 then 102#64 else 26#64))
    (image : loaded riscvInstructions base s) (executable : CodeGrants riscvInstructions base s)
    (bitsFit : bits < 64) (strideFit : stride < 2 ^ 64) (positive : 0 < stride)
    (multiple : stride % 16 = 0) (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (remaining : i + n = 2 ^ bits) (ready : ScanReady bits stride i s)
    (allowed : ArenaGrants (s.reg 10#5) bits stride s.mem) :
    ∃ events, Replay riscvInstructions base s (scanCode bits stride n i) events
      (execute (scanCode bits stride n i) s) := by
  induction n generalizing i s with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    have inside : i < 2 ^ bits := by omega
    let slot : Index bits := ⟨i, inside⟩
    let visited := execute (visitCode stride slot) s
    let next := execute advance visited
    have atVisit : s.pc = base + 26#64 := by simpa only [Nat.succ_ne_zero, if_false] using location
    have entry : VisitReady stride slot s := ⟨ready.count, ready.counter, ready.size⟩
    obtain ⟨_, visit, afterVisit, execVisit, grantsVisit⟩ := visit_replay s slot atVisit image executable
      bitsFit strideFit multiple entry allowed
    have result := visit_effect s slot bitsFit positive strideFit extent multiple entry
    have atAdvance : visited.pc = base + 96#64 := by rw [result.pc, atVisit, BitVec.add_assoc]; rfl
    obtain ⟨_, latch⟩ := fragment_replay advance_checked atAdvance afterVisit execVisit
      (advance_without_data visited)
    obtain ⟨nextImage, nextExec⟩ := latch.keeps_code afterVisit execVisit
    obtain ⟨counter, pc, memory⟩ := advance_effect visited
    have kept (r : Crypto.RISCV64.Reg) (noUpdate : r ≠ 14#5) (untouched : r ∉ visitTargets) :
        next.reg r = s.reg r :=
      (advance_register_frame visited r noUpdate).trans (visit_registers (stride := stride) slot s r untouched)
    have current : visited.reg 14#5 = BitVec.ofNat 64 i :=
      (visit_registers (stride := stride) slot s 14#5 (by decide)).trans ready.counter
    have total : visited.reg 11#5 = BitVec.ofNat 64 (2 ^ bits) :=
      (visit_registers (stride := stride) slot s 11#5 (by decide)).trans ready.length
    have nextIndex : next.reg 14#5 = BitVec.ofNat 64 (i + 1) := by
      rw [counter, current, BitVec.ofNat_add]
    have nextGrants : ArenaGrants (next.reg 10#5) bits stride next.mem := by
      rw [kept 10#5 (by decide) (by decide), memory]
      exact grantsVisit
    have nextReady : ScanReady bits stride (i + 1) next :=
      ⟨nextIndex, (kept 12#5 (by decide) (by decide)).trans ready.size,
       (kept 13#5 (by decide) (by decide)).trans ready.count,
       (kept 11#5 (by decide) (by decide)).trans ready.length⟩
    have nextPC : next.pc = base + (if n = 0 then 102#64 else 26#64) := by
      rw [pc, atAdvance, current, total]
      have continues : i + 1 < 2 ^ bits ↔ n ≠ 0 := by omega
      by_cases last : n = 0
      · have no := mt ((next_below bitsFit inside).mp) (mt continues.mp (not_not_intro last))
        rw [if_neg no, if_pos last, BitVec.add_assoc]
        rfl
      · have yes := (next_below bitsFit inside).mpr (continues.mpr last)
        rw [if_pos yes, if_neg last, BitVec.add_assoc]
        simp [BitVec.add_assoc]
    obtain ⟨_, tail⟩ := ih (i + 1) next nextPC nextImage nextExec (by omega) nextReady nextGrants
    rw [scanCode, dif_pos inside, execute_append, execute_append]
    exact ⟨_, (visit.append latch).append tail⟩

end Crypto.KzgBitReversal.RISCV64
