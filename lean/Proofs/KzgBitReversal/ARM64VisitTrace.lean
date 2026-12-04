import Proofs.KzgBitReversal.ARM64ScalarTrace

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.KzgCellIndices.ARM64 (observations observations_append)

def visitTrace {bits : Nat} (pc sp base : Word) (stride : Nat) (i : Index bits) :
    List InstructionObservation :=
  if i.val < (reversed bits i).val then
    scalarTrace sp (pc + 16) 4 pc ++ scalarTrace sp (pc + 36) 5 (pc + 16) ++
      exchangeTrace (pc + 36) sp (stride / 16)
        (base + BitVec.ofNat 64 (i.val * stride)) (base + BitVec.ofNat 64 ((reversed bits i).val * stride))
  else scalarTrace sp (pc + 60) 4 pc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem visit_observes {bits stride : Nat} (s : Arm64.State) (i : Index bits) (live : s.status = .Running)
    (positive : 0 < bits) (bitsFit : bits < 64) (multiple : stride % 16 = 0)
    (extent : stride < 2 ^ 64) (ready : ScanReady bits stride i.val s) :
    observations (visitCode stride i) s = visitTrace s.pc s.sp (s.readReg64 .x0) stride i := by
  let checked := runDecoded indexPair s
  obtain ⟨rev, pc, memory, status, stack, pointer, _, size, _, counter, _⟩ :=
    index_effect s bits positive bitsFit i ready.counter ready.shift
  have initial := index_trace s i positive bitsFit ready.counter ready.shift live
  by_cases swaps : i.val < (reversed bits i).val
  · let positioned := runDecoded addresses checked
    obtain ⟨left, right, count, placePC, placeMem, placeLive, placeSP, _, _, _, _, _, _⟩ :=
      addresses_effect checked
    have count' : positioned.readReg64 .x14 = BitVec.ofNat 64 (16 * (stride / 16)) := by
      rw [count, size, ready.size, show 16 * (stride / 16) = stride by omega]
    have left' : positioned.readReg64 .x12 = s.readReg64 .x0 + BitVec.ofNat 64 (i.val * stride) := by
      rw [left, pointer, counter, ready.counter, size, ready.size, BitVec.ofNat_mul]
    have right' : positioned.readReg64 .x13 =
        s.readReg64 .x0 + BitVec.ofNat 64 ((reversed bits i).val * stride) := by
      rw [right, pointer, rev, size, ready.size, BitVec.ofNat_mul]
    have grants : grantPairs positioned (stride / 16) := by
      intro j within
      rw [left', right', placeMem, memory, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact ⟨ready.granted i j (by omega), ready.granted (reversed bits i) j (by omega)⟩
    have positionedTrace := address_trace checked (status.trans live)
    have swappedTrace := exchange_observes (stride / 16) positioned (by omega) count' grants
    rw [visitCode, if_pos swaps, observations_append, initial, if_pos swaps,
      observations_append, positionedTrace, swappedTrace, placePC, pc, if_pos swaps,
      placeSP, stack, left', right', visitTrace, if_pos swaps]
    simp only [BitVec.add_assoc, List.append_assoc]
    rfl
  · rw [visitCode, if_neg swaps, List.append_nil, initial, if_neg swaps, visitTrace, if_neg swaps]

end Crypto.KzgBitReversal.ARM64
