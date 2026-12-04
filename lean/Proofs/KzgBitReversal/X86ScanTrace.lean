import Proofs.KzgBitReversal.X86VisitTrace
import Proofs.KzgBitReversal.X86Scan

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

private structure LatchState (base : Val) (bits stride i n : Nat) (s visited next : Cpu) : Prop where
  location : visited.rip = base + 121#64
  live : next.ms = none
  pointer : next.regs.get .rbx = s.regs.get .rbx
  ready : ScanReady bits stride (i + 1) next
  nextPC : next.rip = base + (if n = 0 then 129#64 else 35#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem latch_state {base : Val} {bits stride : Nat} (i n : Nat) (s : Cpu)
    (inside : i < 2 ^ bits) (site : s.rip = base + 35#64) (legal : CodeCanonical base)
    (live : s.ms = none) (bitsFit : bits < 64) (positive : 0 < stride) (strideFit : stride < 2 ^ 64)
    (multiple : stride % 16 = 0) (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (valid : (arena (s.regs.get .rbx) bits stride).Valid)
    (remaining : i + (n + 1) = 2 ^ bits) (ready : ScanReady bits stride i s) :
    let visited := execute (visitCode stride ⟨i, inside⟩) s
    LatchState base bits stride i n s visited (execute advance visited) := by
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
  refine ⟨?_, active, pointer, nextReady, ?_⟩
  · rw [visit.pc, site, BitVec.add_assoc]
    rfl
  · rw [nextPC, site]
    by_cases last : n = 0
    · rw [if_pos last, if_pos last, BitVec.add_assoc]
      rfl
    · rw [if_neg last, if_neg last, BitVec.add_zero]

set_option maxRecDepth 8192 in
theorem scan_trace {base : Val} {bits stride : Nat} (n i : Nat) {s t : Cpu}
    (sPC : s.rip = base + (if n = 0 then 129#64 else 35#64))
    (tPC : t.rip = base + (if n = 0 then 129#64 else 35#64))
    (legal : CodeCanonical base) (sLive : s.ms = none) (tLive : t.ms = none)
    (bitsFit : bits < 64) (strideFit : stride < 2 ^ 64)
    (positive : 0 < stride) (multiple : stride % 16 = 0) (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (valid : (arena (s.regs.get .rbx) bits stride).Valid) (array : s.regs.get .rbx = t.regs.get .rbx)
    (remaining : i + n = 2 ^ bits) (sReady : ScanReady bits stride i s) (tReady : ScanReady bits stride i t) :
    observations (scanCode bits stride n i) s = observations (scanCode bits stride n i) t := by
  induction n generalizing i s t with
  | zero => rfl
  | succ n ih =>
    have inside : i < 2 ^ bits := by omega
    let slot : Index bits := ⟨i, inside⟩
    have sSite : s.rip = base + 35#64 := by simpa only [Nat.succ_ne_zero, if_false] using sPC
    have tSite : t.rip = base + 35#64 := by simpa only [Nat.succ_ne_zero, if_false] using tPC
    have a := latch_state i n s inside sSite legal sLive bitsFit positive strideFit multiple extent valid remaining sReady
    have b := latch_state i n t inside tSite legal tLive bitsFit positive strideFit multiple extent
      (by rwa [← array]) remaining tReady
    have visit := visit_trace slot sSite tSite legal sLive tLive bitsFit strideFit multiple
      ⟨sReady.count, sReady.counter, sReady.size⟩ ⟨tReady.count, tReady.counter, tReady.size⟩ array
    have latch : observations advance (execute (visitCode stride slot) s) =
        observations advance (execute (visitCode stride slot) t) := by
      apply fragment_public advance_checked (a.location.trans b.location.symm) a.live b.live
      rw [advance_data, advance_data]
    have tail := ih (i + 1) a.nextPC b.nextPC a.live b.live (by rwa [a.pointer])
      (by rw [a.pointer, b.pointer, array]) (by omega) a.ready b.ready
    simp only [scanCode, dif_pos inside, observations_append, execute_append]
    exact congrArg₂ List.append (congrArg₂ List.append visit latch) tail

end Crypto.KzgBitReversal.X86_64
