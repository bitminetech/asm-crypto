import Proofs.KzgBitReversal.ARM64VisitTrace

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.KzgCellIndices.ARM64 (observations observations_append)

def scanTrace (pc sp base : Word) (bits stride : Nat) : Nat → Nat → List InstructionObservation
  | 0, _ => []
  | n + 1, i =>
    if inside : i < 2 ^ bits then
      visitTrace pc sp base stride ⟨i, inside⟩ ++
        scalarTrace sp (if n = 0 then pc + 72 else pc) 3 (pc + 60) ++
        scanTrace pc sp base bits stride n (i + 1)
    else []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem scan_observes {bits stride : Nat} (n i : Nat) (s : Arm64.State)
    (live : s.status = .Running) (bitsPositive : 0 < bits) (bitsFit : bits < 64)
    (positive : 0 < stride) (multiple : stride % 16 = 0)
    (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (remaining : i + n = 2 ^ bits) (ready : ScanReady bits stride i s) :
    observations (scanCode bits stride n i) s =
      scanTrace s.pc s.sp (s.readReg64 .x0) bits stride n i := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have inside : i < 2 ^ bits := by omega
    let slot : Index bits := ⟨i, inside⟩
    let visited := runDecoded (visitCode stride slot) s
    let next := runDecoded advance visited
    have visit := visit_effect s slot bitsPositive bitsFit positive multiple extent ready.counter
      ready.shift ready.size ready.granted
    obtain ⟨counter, pc, memory, nextLive, stack, pointer, length, size, shift, _⟩ := advance_effect visited
    have afterLive := nextLive.trans (visit.live.trans live)
    have nextIndex : next.readReg64 .x10 = BitVec.ofNat 64 (i + 1) := by
      rw [counter, visit.index, ready.counter, BitVec.ofNat_add]
      rfl
    have nextGrants : arenaGrants (next.readReg64 .x0) bits stride next.mem := by
      rw [pointer, visit.base, memory]
      exact visit.grants ready.granted
    have nextReady : ScanReady bits stride (i + 1) next :=
      ⟨nextIndex, size.trans (visit.strideReg.trans ready.size), shift.trans (visit.shift.trans ready.shift),
        length.trans (visit.length.trans ready.length), nextGrants⟩
    have nextPC : next.pc = (if n = 0 then s.pc + 72 else s.pc) := by
      rw [pc, visit.pc, visit.index, visit.length, ready.counter, ready.length]
      have continues : i + 1 < 2 ^ bits ↔ n ≠ 0 := by omega
      by_cases last : n = 0
      · simp only [before_next bitsFit inside, continues, last, if_true, if_false, BitVec.add_assoc]
        rfl
      · have go : ((BitVec.ofNat 64 i) + 1#64).toNat < (BitVec.ofNat 64 (2 ^ bits)).toNat :=
          (before_next bitsFit inside).mpr (continues.mpr last)
        rw [if_pos go, if_neg last, BitVec.add_sub_cancel]
    have advanceValues := advance_trace visited (visit.live.trans live)
    rw [← pc] at advanceValues
    have restValues := ih (i + 1) next afterLive (by omega) nextReady
    rw [scanCode, dif_pos inside, observations_append, observations_append,
      visit_observes s slot live bitsPositive bitsFit multiple (stride_bound bits stride bitsPositive extent) ready,
      advanceValues, Crypto.KzgCellIndices.ARM64.run_append, restValues, nextPC, stack, visit.stack, pointer, visit.base, visit.pc, scanTrace, dif_pos inside]
    by_cases last : n = 0
    · subst n
      rfl
    · rw [if_neg last]

end Crypto.KzgBitReversal.ARM64
