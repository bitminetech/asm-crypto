import Proofs.KzgBitReversal.ARM64ExchangeReplay

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.KzgCellIndices.ARM64 (run_append)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay)

private theorem address_checked : checkStraightLine image 32 addresses = true := by decide +kernel

theorem visit_replay {base : Word} {bits stride : Nat} (s : Arm64.State) (i : Index bits)
    (atVisit : s.pc = base + 16#64) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) (positive : 0 < bits) (bitsFit : bits < 64)
    (extent : stride < 2 ^ 64) (multiple : stride % 16 = 0)
    (ready : ScanReady bits stride i.val s) :
    ∃ events, Replay (image base) s (visitCode stride i) events (runDecoded (visitCode stride i) s) ∧
      (image base).CodeLoaded (runDecoded (visitCode stride i) s).mem := by
  let checked := runDecoded indexPair s
  obtain ⟨rev, pc, memory, status, _, pointer, _, size, _, counter, _⟩ :=
    index_effect s bits positive bitsFit i ready.counter ready.shift
  obtain ⟨_, first⟩ := index_replay s atVisit loaded live (status.trans live)
  have loadedNext : (image base).CodeLoaded checked.mem := by rwa [memory]
  by_cases swaps : i.val < (reversed bits i).val
  · let positioned := runDecoded addresses checked
    have addressPC : checked.pc = base + 32#64 := by
      rw [pc, if_pos swaps, atVisit, BitVec.add_assoc]
      rfl
    obtain ⟨left, right, count, placePC, placeMem, placeLive, _, _, _, _, _, _, _⟩ :=
      addresses_effect checked
    have placed : positioned.pc = base + 52#64 := by
      rw [placePC, addressPC, BitVec.add_assoc]
      rfl
    have active := placeLive.trans (status.trans live)
    obtain ⟨_, position⟩ := fragment_replay address_checked addressPC loadedNext active
    have loadedAtSwap : (image base).CodeLoaded positioned.mem := by rwa [placeMem]
    have count' : positioned.readReg64 .x14 = BitVec.ofNat 64 (16 * (stride / 16)) := by
      rw [count, size, ready.size, show 16 * (stride / 16) = stride by omega]
    have grants : grantPairs positioned (stride / 16) := by
      intro j within
      rw [left, right, pointer, counter, ready.counter, rev, size, ready.size,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, placeMem, memory, BitVec.add_assoc, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact ⟨ready.granted i j (by omega), ready.granted (reversed bits i) j (by omega)⟩
    obtain ⟨_, replaced, finalCode⟩ := exchange_replay (stride / 16) positioned placed loadedAtSwap
      active (by omega) count' grants
    rw [visitCode, if_pos swaps, run_append, run_append]
    exact ⟨_, first.append (position.append replaced), finalCode⟩
  · rw [visitCode, if_neg swaps, List.append_nil]
    exact ⟨_, first, loadedNext⟩

end Crypto.KzgBitReversal.ARM64
