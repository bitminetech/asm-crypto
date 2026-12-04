import Proofs.KzgBitReversal.X86VisitReplay

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem scan_replay {base : Val} {authority : Authority} {bits stride : Nat} (n i : Nat) (s : Cpu)
    (location : s.rip = base + (if n = 0 then 129#64 else 35#64))
    (image : loaded x86Instructions base s) (entry : CodeGrants base authority)
    (legal : CodeCanonical base) (live : s.ms = none)
    (bitsFit : bits < 64) (strideFit : stride < 2 ^ 64)
    (positive : 0 < stride) (multiple : stride % 16 = 0) (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (valid : (arena (s.regs.get .rbx) bits stride).Valid)
    (remaining : i + n = 2 ^ bits)
    (ready : ScanReady bits stride i s)
    (allowed : ArenaGrants authority (s.regs.get .rbx) bits stride) :
    ∃ events, Replay x86Instructions base authority s (scanCode bits stride n i) events
      (execute (scanCode bits stride n i) s) := by
  induction n generalizing i s with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    have inside : i < 2 ^ bits := by omega
    let slot : Index bits := ⟨i, inside⟩
    let visited := execute (visitCode stride slot) s
    let next := execute advance visited
    have site : s.rip = base + 35#64 :=
      by simpa only [Nat.succ_ne_zero, if_false] using location
    have visitReady : VisitReady stride slot s := ⟨ready.count, ready.counter, ready.size⟩
    obtain ⟨_, body⟩ := visit_replay s slot site image entry legal live bitsFit strideFit multiple visitReady allowed
    have bodyImage := keeps_code body image entry
    have visit := visit_effect s slot live site legal bitsFit positive strideFit extent valid multiple
      visitReady
    have jump : visited.rip + (-86#64) = s.rip := by
      rw [visit.pc, BitVec.add_assoc]
      have sum : 86#64 + (-86#64) = 0#64 := by decide +kernel
      rw [sum, BitVec.add_zero]
    have dest : canonical (visited.rip + (-86#64)) = true := by rw [jump, site]; exact legal 35 (by decide)
    obtain ⟨pc, regs, memory, active⟩ := advance_effect visited visit.live dest
    have pointer : next.regs.get .rbx = s.regs.get .rbx := by
      rw [regs]
      simpa (config := {decide := true}) [Regs.get_set_ne] using visit.frame.pointer
    have nextIndex : next.regs.get .r14 = BitVec.ofNat 64 (i + 1) := by
      rw [regs, Regs.get_set_same, visit.frame.counter, ready.counter, BitVec.ofNat_add]
    have nextReady : ScanReady bits stride (i + 1) next := by
      refine ⟨nextIndex, ?_, ?_, ?_⟩
      all_goals rw [regs]
      · simpa (config := {decide := true}) [Regs.get_set_ne] using visit.frame.size.trans ready.size
      · simpa (config := {decide := true}) [Regs.get_set_ne] using visit.frame.count.trans ready.count
      · simpa (config := {decide := true}) [Regs.get_set_ne] using visit.frame.length.trans ready.length
    have nextPC : next.rip = s.rip + if n = 0 then 94#64 else 0#64 := by
      rw [pc, visit.frame.counter, visit.frame.length, ready.counter, ready.length]
      have continues : i + 1 < 2 ^ bits ↔ n ≠ 0 := by omega
      by_cases last : n = 0
      · have no := mt ((next_below bitsFit inside).mp) (mt continues.mp (not_not_intro last))
        rw [if_neg no, if_pos last, visit.pc, BitVec.add_assoc]
        rfl
      · have yes := (next_below bitsFit inside).mpr (continues.mpr last)
        rw [if_pos yes, if_neg last, jump, BitVec.add_zero]
    have latchPC : visited.rip = base + 121#64 := by
      rw [visit.pc, site, BitVec.add_assoc]
      rfl
    obtain ⟨_, latch⟩ := fragment_replay advance_checked latchPC bodyImage entry
      (advance_without_data authority visited) active
    have nextImage := keeps_code latch bodyImage entry
    have nextValid : (arena (next.regs.get .rbx) bits stride).Valid := by rwa [pointer]
    have nextAllowed : ArenaGrants authority (next.regs.get .rbx) bits stride := by rwa [pointer]
    have nextLocation : next.rip = base + (if n = 0 then 129#64 else 35#64) := by
      rw [nextPC, site]
      by_cases last : n = 0
      · rw [if_pos last, if_pos last, BitVec.add_assoc]
        rfl
      · rw [if_neg last, if_neg last, BitVec.add_zero]
    obtain ⟨_, tail⟩ := ih (i + 1) next nextLocation nextImage active nextValid (by omega) nextReady nextAllowed
    rw [scanCode, dif_pos inside, execute_append, execute_append]
    exact ⟨_, (body.append latch).append tail⟩

end Crypto.KzgBitReversal.X86_64
