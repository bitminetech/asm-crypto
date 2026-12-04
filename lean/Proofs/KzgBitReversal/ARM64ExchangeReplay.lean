import Proofs.KzgBitReversal.ARM64Sites

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.KzgCellIndices.ARM64 (run_append)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay checkStraightLine_permitted)

private theorem exchange_checked : checkStraightLine image 52 exchange = true := by decide +kernel

theorem exchange_replay {base : Word} (n : Nat) (s : Arm64.State)
    (location : s.pc = base + 52#64) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) (fits : 16 * n < 2 ^ 64)
    (remaining : s.readReg64 .x14 = BitVec.ofNat 64 (16 * n)) (grant : grantPairs s n) :
    ∃ events, Replay (image base) s (exchangeCode n) events (runDecoded (exchangeCode n) s) ∧
      (image base).CodeLoaded (runDecoded (exchangeCode n) s).mem := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil s live, loaded⟩
  | succ n ih =>
    let next := runDecoded exchange s
    have one := pair_iteration n s fits remaining grant
    obtain ⟨frontEvents, front⟩ := fragment_replay exchange_checked location loaded (one.live.trans live)
    have kept := front.keeps_code (checkStraightLine_permitted exchange_checked) loaded
    cases n with
    | zero =>
      refine ⟨frontEvents, ?_, ?_⟩
      · simpa only [exchangeCode, List.append_nil] using front
      · simpa only [exchangeCode, List.append_nil] using kept
    | succ n =>
      have nextAt : next.pc = base + 52#64 := by
        simpa only [Nat.succ_ne_zero, if_false, location] using one.pc
      obtain ⟨_, rest, finalCode⟩ := ih next nextAt kept (one.live.trans live) (by omega)
        one.count one.grants
      rw [exchangeCode, run_append]
      exact ⟨_, front.append rest, finalCode⟩

end Crypto.KzgBitReversal.ARM64
