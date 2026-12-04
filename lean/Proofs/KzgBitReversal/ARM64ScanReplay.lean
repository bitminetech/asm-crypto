import Proofs.KzgBitReversal.ARM64VisitReplay

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.KzgCellIndices.ARM64 (run_append)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay)

private theorem advance_checked : checkStraightLine image 76 advance = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem scan_replay {base : Word} {bits stride : Nat} (n i : Nat) (s : Arm64.State)
    (location : s.pc = base + (if n = 0 then 88#64 else 16#64))
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (bitsPositive : 0 < bits) (bitsFit : bits < 64)
    (positive : 0 < stride) (multiple : stride % 16 = 0)
    (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (remaining : i + n = 2 ^ bits) (ready : ScanReady bits stride i s) :
    ∃ events, Replay (image base) s (scanCode bits stride n i) events
      (runDecoded (scanCode bits stride n i) s) ∧
      (image base).CodeLoaded (runDecoded (scanCode bits stride n i) s).mem := by
  induction n generalizing i s with
  | zero => exact ⟨[], .nil s live, loaded⟩
  | succ n ih =>
    have inside : i < 2 ^ bits := by omega
    let slot : Index bits := ⟨i, inside⟩
    let visited := runDecoded (visitCode stride slot) s
    let next := runDecoded advance visited
    have start : s.pc = base + 16#64 :=
      by simpa only [Nat.succ_ne_zero, if_false] using location
    have visit := visit_effect s slot bitsPositive bitsFit positive multiple extent ready.counter
      ready.shift ready.size ready.granted
    obtain ⟨_, body, bodyLoaded⟩ := visit_replay s slot start loaded live bitsPositive bitsFit
      (stride_bound bits stride bitsPositive extent) multiple ready
    obtain ⟨counter, pc, memory, nextLive, _, pointer, length, size, shift, _⟩ := advance_effect visited
    have advancePC : visited.pc = base + 76#64 := by
      rw [visit.pc, start, BitVec.add_assoc]
      rfl
    have afterLive := nextLive.trans (visit.live.trans live)
    obtain ⟨_, latch⟩ := fragment_replay advance_checked advancePC bodyLoaded afterLive
    have nextLoaded : (image base).CodeLoaded next.mem := by rwa [memory]
    have nextIndex : next.readReg64 .x10 = BitVec.ofNat 64 (i + 1) := by
      rw [counter, visit.index, ready.counter, BitVec.ofNat_add]
      rfl
    have nextGrants : arenaGrants (next.readReg64 .x0) bits stride next.mem := by
      rw [pointer, visit.base, memory]
      exact visit.grants ready.granted
    have nextReady : ScanReady bits stride (i + 1) next :=
      ⟨nextIndex, size.trans (visit.strideReg.trans ready.size), shift.trans (visit.shift.trans ready.shift),
        length.trans (visit.length.trans ready.length), nextGrants⟩
    have nextPC : next.pc = base + (if n = 0 then 88#64 else 16#64) := by
      rw [pc, advancePC, visit.index, visit.length, ready.counter, ready.length]
      have continues : i + 1 < 2 ^ bits ↔ n ≠ 0 := by omega
      by_cases last : n = 0
      · simp only [before_next bitsFit inside, continues, last, not_true_eq_false, if_true, if_false,
          BitVec.add_assoc]
        rfl
      · have go : ((BitVec.ofNat 64 i) + 1#64).toNat < (BitVec.ofNat 64 (2 ^ bits)).toNat :=
          (before_next bitsFit inside).mpr (continues.mpr last)
        rw [if_pos go, if_neg last, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
    obtain ⟨_, tail, finalLoaded⟩ := ih (i + 1) next nextPC nextLoaded afterLive (by omega) nextReady
    rw [scanCode, dif_pos inside, run_append, run_append]
    exact ⟨_, (body.append latch).append tail, finalLoaded⟩

end Crypto.KzgBitReversal.ARM64
