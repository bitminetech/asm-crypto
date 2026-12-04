import Proofs.KzgBitReversal.RISCV64Visit
import Proofs.KzgBitReversal.RISCV64Advance

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (execute_append)

def scanCode (bits stride : Nat) : Nat → Nat → List Op
  | 0, _ => []
  | n + 1, i =>
    if fits : i < 2 ^ bits then visitCode stride ⟨i, fits⟩ ++ advance ++ scanCode bits stride n (i + 1)
    else []

structure ScanReady (bits stride i : Nat) (s : CPU) : Prop where
  counter : s.reg 14#5 = BitVec.ofNat 64 i
  size : s.reg 12#5 = BitVec.ofNat 64 stride
  count : s.reg 13#5 = BitVec.ofNat 64 bits
  length : s.reg 11#5 = BitVec.ofNat 64 (2 ^ bits)

structure ScanResult {bits : Nat} (stride i n : Nat) (source : Index bits → Fin stride → BitVec 8)
    (s out : CPU) : Prop where
  result : PrefixCorrect source (entries (s.reg 10#5) out.mem.read8) (i + n)
  base : out.reg 10#5 = s.reg 10#5
  link : out.reg 1#5 = s.reg 1#5
  pc : out.pc = s.pc + if n = 0 then 0#64 else 76#64

theorem next_below {bits i : Nat} (bitsFit : bits < 64) (inside : i < 2 ^ bits) :
    (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 (2 ^ bits)) = true ↔ i + 1 < 2 ^ bits := by
  have limit : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) bitsFit
  have next : i + 1 < 2 ^ 64 := by omega
  change (BitVec.ofNat 64 i + BitVec.ofNat 64 1).ult (BitVec.ofNat 64 (2 ^ bits)) = true ↔ _
  rw [← BitVec.ofNat_add]
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit, Nat.mod_eq_of_lt next]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem scan_effect {bits stride : Nat} (n i : Nat) (s : CPU)
    (bitsFit : bits < 64) (strideFit : stride < 2 ^ 64)
    (positive : 0 < stride) (multiple : stride % 16 = 0) (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (remaining : i + n = 2 ^ bits)
    (ready : ScanReady bits stride i s) (source : Index bits → Fin stride → BitVec 8)
    (correct : PrefixCorrect source (entries (s.reg 10#5) s.mem.read8) i) :
    ScanResult stride i n source s (execute (scanCode bits stride n i) s) := by
  induction n generalizing i s with
  | zero => exact ⟨by simpa [scanCode, execute] using correct, rfl, rfl, (BitVec.add_zero _).symm⟩
  | succ n ih =>
    have inside : i < 2 ^ bits := by omega
    let slot : Index bits := ⟨i, inside⟩
    let visited := execute (visitCode stride slot) s
    let next := execute advance visited
    have visit := visit_effect s slot bitsFit positive strideFit extent multiple
      ⟨ready.count, ready.counter, ready.size⟩
    obtain ⟨counter, pc, memory⟩ := advance_effect visited
    have base : next.reg 10#5 = s.reg 10#5 :=
      (advance_register_frame visited 10#5 (by decide)).trans (visit_registers (stride := stride) slot s 10#5 (by decide))
    have link : next.reg 1#5 = s.reg 1#5 :=
      (advance_register_frame visited 1#5 (by decide)).trans (visit_registers (stride := stride) slot s 1#5 (by decide))
    have visitingCounter := visit_registers (stride := stride) slot s 14#5 (by decide)
    have visitingCount := visit_registers (stride := stride) slot s 13#5 (by decide)
    have visitingLength := visit_registers (stride := stride) slot s 11#5 (by decide)
    have visitingStride := visit_registers (stride := stride) slot s 12#5 (by decide)
    have nextCounter : next.reg 14#5 = BitVec.ofNat 64 (i + 1) := by
      rw [counter, visitingCounter, ready.counter, BitVec.ofNat_add]
    have nextReady : ScanReady bits stride (i + 1) next := ⟨nextCounter,
      (advance_register_frame visited 12#5 (by decide)).trans (visitingStride.trans ready.size),
      (advance_register_frame visited 13#5 (by decide)).trans (visitingCount.trans ready.count),
      (advance_register_frame visited 11#5 (by decide)).trans (visitingLength.trans ready.length)⟩
    have nextCorrect : PrefixCorrect source (entries (next.reg 10#5) next.mem.read8) (i + 1) := by
      rw [base, memory, visit.values]
      exact prefix_step slot correct
    have tail := ih (i + 1) next (by omega) nextReady nextCorrect
    have nextPC : next.pc = s.pc + if n = 0 then 76#64 else 0#64 := by
      rw [pc, visit.pc, visitingCounter, visitingLength, ready.counter, ready.length]
      have continues : i + 1 < 2 ^ bits ↔ n ≠ 0 := by omega
      by_cases last : n = 0
      · have no := mt ((next_below bitsFit inside).mp) (mt continues.mp (not_not_intro last))
        rw [if_neg no, if_pos last, BitVec.add_assoc]
        rfl
      · have yes := (next_below bitsFit inside).mpr (continues.mpr last)
        rw [if_pos yes, if_neg last, BitVec.add_assoc]
        simp [BitVec.add_assoc]
    rw [scanCode, dif_pos inside, execute_append, execute_append]
    refine ⟨?_, tail.base.trans base, tail.link.trans link, ?_⟩
    · have count : i + 1 + n = i + (n + 1) := by omega
      rw [← base, ← count]
      exact tail.result
    · rw [tail.pc, nextPC]
      by_cases last : n = 0 <;> simp [last]

end Crypto.KzgBitReversal.RISCV64
