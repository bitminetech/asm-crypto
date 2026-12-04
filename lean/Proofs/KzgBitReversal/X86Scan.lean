import Proofs.KzgBitReversal.X86Visit

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def scanCode (bits stride : Nat) : Nat → Nat → List Instr
  | 0, _ => []
  | n + 1, i =>
    if fits : i < 2 ^ bits then visitCode stride ⟨i, fits⟩ ++ advance ++ scanCode bits stride n (i + 1)
    else []

structure ScanReady (bits stride i : Nat) (s : Cpu) : Prop where
  counter : s.regs.get .r14 = BitVec.ofNat 64 i
  size : s.regs.get .r12 = BitVec.ofNat 64 stride
  count : s.regs.get .r13 = BitVec.ofNat 64 bits
  length : s.regs.get .rbp = BitVec.ofNat 64 (2 ^ bits)

structure ScanResult {bits : Nat} (stride i n : Nat) (source : Index bits → Fin stride → BitVec 8)
    (s out : Cpu) : Prop where
  result : PrefixCorrect source (entries (s.regs.get .rbx) out.mem.read) (i + n)
  pointer : out.regs.get .rbx = s.regs.get .rbx
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  pc : out.rip = s.rip + if n = 0 then 0#64 else 94#64
  outside : ∀ p, ¬(arena (s.regs.get .rbx) bits stride).Contains p → out.mem.read p = s.mem.read p

theorem next_below {bits i : Nat} (bitsFit : bits < 64) (inside : i < 2 ^ bits) :
    (BitVec.ofNat 64 i + 1#64).toNat < (BitVec.ofNat 64 (2 ^ bits)).toNat ↔ i + 1 < 2 ^ bits := by
  have limit : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) bitsFit
  have next : i + 1 < 2 ^ 64 := by omega
  change (BitVec.ofNat 64 i + BitVec.ofNat 64 1).toNat < (BitVec.ofNat 64 (2 ^ bits)).toNat ↔ _
  rw [← BitVec.ofNat_add]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit, Nat.mod_eq_of_lt next]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem scan_effect {base : Val} {bits stride : Nat} (n i : Nat) (s : Cpu)
    (site : s.rip = base + 35#64) (legal : CodeCanonical base) (live : s.ms = none)
    (bitsFit : bits < 64) (strideFit : stride < 2 ^ 64)
    (positive : 0 < stride) (multiple : stride % 16 = 0) (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (valid : (arena (s.regs.get .rbx) bits stride).Valid)
    (remaining : i + n = 2 ^ bits)
    (ready : ScanReady bits stride i s) (source : Index bits → Fin stride → BitVec 8)
    (correct : PrefixCorrect source (entries (s.regs.get .rbx) s.mem.read) i) :
    ScanResult stride i n source s (execute (scanCode bits stride n i) s) := by
  induction n generalizing i s with
  | zero =>
    exact ⟨by simpa [scanCode, execute] using correct, rfl, rfl, live, (BitVec.add_zero _).symm, fun _ _ => rfl⟩
  | succ n ih =>
    have inside : i < 2 ^ bits := by omega
    let slot : Index bits := ⟨i, inside⟩
    let visited := execute (visitCode stride slot) s
    let next := execute advance visited
    have visit := visit_effect s slot live site legal bitsFit positive strideFit extent valid multiple
      ⟨ready.count, ready.counter, ready.size⟩
    have jump : visited.rip + (-86#64) = s.rip := by
      rw [visit.pc, BitVec.add_assoc]
      have sum : 86#64 + (-86#64) = 0#64 := by decide +kernel
      rw [sum, BitVec.add_zero]
    have dest : canonical (visited.rip + (-86#64)) = true := by rw [jump, site]; exact legal 35 (by decide)
    obtain ⟨pc, regs, memory, active⟩ := advance_effect visited visit.live dest
    have pointer : next.regs.get .rbx = s.regs.get .rbx := by
      rw [regs]
      simpa (config := {decide := true}) [Regs.get_set_ne] using visit.frame.pointer
    have stack : next.regs.get .rsp = s.regs.get .rsp := by
      rw [regs]
      simpa (config := {decide := true}) [Regs.get_set_ne] using visit.frame.stack
    have nextIndex : next.regs.get .r14 = BitVec.ofNat 64 (i + 1) := by
      rw [regs, Regs.get_set_same, visit.frame.counter, ready.counter, BitVec.ofNat_add]
    have nextReady : ScanReady bits stride (i + 1) next := by
      refine ⟨nextIndex, ?_, ?_, ?_⟩
      all_goals rw [regs]
      · simpa (config := {decide := true}) [Regs.get_set_ne] using visit.frame.size.trans ready.size
      · simpa (config := {decide := true}) [Regs.get_set_ne] using visit.frame.count.trans ready.count
      · simpa (config := {decide := true}) [Regs.get_set_ne] using visit.frame.length.trans ready.length
    have nextCorrect : PrefixCorrect source (entries (next.regs.get .rbx) next.mem.read) (i + 1) := by
      rw [pointer, memory, visit.values]
      exact prefix_step slot correct
    have nextPC : next.rip = s.rip + if n = 0 then 94#64 else 0#64 := by
      rw [pc, visit.frame.counter, visit.frame.length, ready.counter, ready.length]
      have continues : i + 1 < 2 ^ bits ↔ n ≠ 0 := by omega
      by_cases last : n = 0
      · have no := mt ((next_below bitsFit inside).mp) (mt continues.mp (not_not_intro last))
        rw [if_neg no, if_pos last, visit.pc, BitVec.add_assoc]
        rfl
      · have yes := (next_below bitsFit inside).mpr (continues.mpr last)
        rw [if_pos yes, if_neg last, jump, BitVec.add_zero]
    rw [scanCode, dif_pos inside, execute_append, execute_append]
    by_cases last : n = 0
    · subst n
      have done : execute (scanCode bits stride 0 (i + 1)) next = next := rfl
      rw [done]
      refine ⟨by simpa [pointer] using nextCorrect, pointer, stack, active, by simpa using nextPC, ?_⟩
      intro p outside
      rw [memory]
      exact visit.outside p outside
    · have nextSite : next.rip = base + 35#64 := by simpa [last, site] using nextPC
      have nextValid : (arena (next.regs.get .rbx) bits stride).Valid := by rwa [pointer]
      have tail := ih (i + 1) next nextSite active nextValid (by omega) nextReady nextCorrect
      refine ⟨?_, tail.pointer.trans pointer, tail.stack.trans stack, tail.live, ?_, ?_⟩
      · have counter : i + 1 + n = i + (n + 1) := by omega
        rw [← pointer, ← counter]
        exact tail.result
      · rw [tail.pc, nextPC]
        simp [last]
      · intro p outside
        rw [tail.outside p (by rwa [pointer]), memory]
        exact visit.outside p outside

end Crypto.KzgBitReversal.X86_64
