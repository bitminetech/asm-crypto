import Proofs.KzgBitReversal.ARM64Visit

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.KzgCellIndices.ARM64 (run_append)

def scanCode (bits stride : Nat) : Nat → Nat → List Arm64.Instr
  | 0, _ => []
  | n + 1, i =>
    if fits : i < 2 ^ bits then visitCode stride ⟨i, fits⟩ ++ advance ++ scanCode bits stride n (i + 1)
    else []

structure ScanReady (bits stride i : Nat) (s : Arm64.State) : Prop where
  counter : s.readReg64 .x10 = BitVec.ofNat 64 i
  size : s.readReg64 .x2 = BitVec.ofNat 64 stride
  shift : s.readReg64 .x9 = BitVec.ofNat 64 (64 - bits)
  length : s.readReg64 .x1 = BitVec.ofNat 64 (2 ^ bits)
  granted : arenaGrants (s.readReg64 .x0) bits stride s.mem

structure ScanResult {bits : Nat} (stride i n : Nat) (source : Index bits → Fin stride → BitVec 8)
    (s out : Arm64.State) : Prop where
  result : PrefixCorrect source (entries (s.readReg64 .x0) out.mem.read8) (i + n)
  base : out.readReg64 .x0 = s.readReg64 .x0
  stack : out.sp = s.sp
  live : out.status = s.status
  link : out.readReg64 .lr = s.readReg64 .lr
  pc : out.pc = s.pc + if n = 0 then 0 else 72

theorem before_next {bits i : Nat} (bitsFit : bits < 64) (inside : i < 2 ^ bits) :
    ((BitVec.ofNat 64 i) + 1#64).toNat < (BitVec.ofNat 64 (2 ^ bits)).toNat ↔ i + 1 < 2 ^ bits := by
  have fits : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) bitsFit
  have next : i + 1 < 2 ^ 64 := by omega
  change ((BitVec.ofNat 64 i) + BitVec.ofNat 64 1).toNat < (BitVec.ofNat 64 (2 ^ bits)).toNat ↔ _
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt next, Nat.mod_eq_of_lt fits]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem scan_effect {bits stride : Nat} (n i : Nat) (s : Arm64.State)
    (bitsPositive : 0 < bits) (bitsFit : bits < 64)
    (positive : 0 < stride) (multiple : stride % 16 = 0) (fits : 2 ^ bits * stride ≤ 2 ^ 64)
    (remaining : i + n = 2 ^ bits)
    (ready : ScanReady bits stride i s) (source : Index bits → Fin stride → BitVec 8)
    (correct : PrefixCorrect source (entries (s.readReg64 .x0) s.mem.read8) i) :
    ScanResult stride i n source s (runDecoded (scanCode bits stride n i) s) := by
  induction n generalizing i s with
  | zero =>
    exact ⟨by simpa [scanCode, runDecoded] using correct, rfl, rfl, rfl, rfl,
      by simp [scanCode, runDecoded]⟩
  | succ n ih =>
    have inside : i < 2 ^ bits := by omega
    let slot : Index bits := ⟨i, inside⟩
    let visited := runDecoded (visitCode stride slot) s
    let next := runDecoded advance visited
    have visit := visit_effect s slot bitsPositive bitsFit positive multiple fits ready.counter ready.shift
      ready.size ready.granted
    obtain ⟨counter, pc, memory, live, stack, base, length, size, shift, link⟩ := advance_effect visited
    have base' := base.trans visit.base
    have counter' : next.readReg64 .x10 = BitVec.ofNat 64 (i + 1) := by
      rw [counter, visit.index, ready.counter, BitVec.ofNat_add]
      rfl
    have grants : arenaGrants (next.readReg64 .x0) bits stride next.mem := by
      rw [base', memory]
      exact visit.grants ready.granted
    have boot : ScanReady bits stride (i + 1) next :=
      ⟨counter', size.trans (visit.strideReg.trans ready.size), shift.trans (visit.shift.trans ready.shift),
        length.trans (visit.length.trans ready.length), grants⟩
    have prefix' : PrefixCorrect source (entries (next.readReg64 .x0) next.mem.read8) (i + 1) := by
      rw [base', memory, visit.entries]
      exact prefix_step slot correct
    have tail := ih (i + 1) next (by omega) boot prefix'
    have afterCount : i + 1 + n = i + (n + 1) := by omega
    have loopPC : next.pc = s.pc + if n = 0 then 72 else 0 := by
      rw [pc, visit.pc, visit.index, visit.length, ready.counter, ready.length]
      have continues : i + 1 < 2 ^ bits ↔ n ≠ 0 := by omega
      by_cases last : n = 0
      · simp only [before_next bitsFit inside, continues, last, not_true_eq_false, if_true, if_false,
          BitVec.add_assoc]
        rfl
      · simp only [before_next bitsFit inside, continues, last, not_false_eq_true, if_true, if_false,
          BitVec.add_sub_cancel, BitVec.add_zero]
        rw [if_pos last]
        exact (BitVec.add_zero s.pc).symm
    rw [scanCode, dif_pos inside, run_append, run_append]
    refine ⟨?_, tail.base.trans base', tail.stack.trans (stack.trans visit.stack),
      tail.live.trans (live.trans visit.live), tail.link.trans (link.trans visit.link), ?_⟩
    · rw [← base', ← afterCount]
      exact tail.result
    · rw [tail.pc, loopPC]
      by_cases last : n = 0 <;> simp [last]

end Crypto.KzgBitReversal.ARM64
