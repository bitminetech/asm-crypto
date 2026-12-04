import Proofs.AES128GHASH.ARM64.InnerWide
import Proofs.AES128GHASH.ARM64.Outer

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.Poly1305.ARM64
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)

def multiplyCycleCode := body ++ latch

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cycle_checked : checkStraightLine image 0x7c multiplyCycleCode = true := by
  decide +kernel

def innerCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => innerCode n ++ multiplyCycleCode

theorem inner_code_count (n : Nat) : (innerCode n).length = 14 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [innerCode, ih, Nat.mul_add, show multiplyCycleCode.length = 14 by rfl]

theorem inner_code_local (n : Nat) : (innerCode n).all localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [innerCode, ih, checkStraightLine_permitted cycle_checked]

private theorem cycle_run (s : Arm64.State) :
    runDecoded multiplyCycleCode s = cycle s := by
  simp only [multiplyCycleCode, cycle, run_append]

theorem inner_replay {base : BitVec 64} (s : Arm64.State) (n : Nat)
    (constant : hasReduction s) (start : remaining s = 128#64) (nFit : n ≤ 128)
    (pc : s.pc = base + 0x7c#64) (live : s.status = .Running) (loaded : (image base).CodeLoaded s.mem) :
    ∃ obs, Replay (image base) s (innerCode n) obs (runMultiply s n) ∧ obs.length = 14 * n := by
  induction n with
  | zero => exact ⟨[], .nil s live, rfl⟩
  | succ n ih =>
    let current := runMultiply s n
    obtain ⟨trace, earlier, _⟩ := ih (by omega)
    obtain ⟨_, _, _, _, _, here, nextConst, _⟩ :=
      multiply_effect s constant 128 n (by decide) (by omega) start
    have atBody : current.pc = base + BitVec.ofNat 64 0x7c := by
      rw [show current.pc = _ from here, if_neg (by omega)]
      exact pc
    have finish := (cycle_effect current nextConst).2.2.2.2.1.trans earlier.done_running
    obtain ⟨seen, step⟩ := fragment_replay cycle_checked atBody
      (earlier.keeps_code (inner_code_local n) loaded) (by rw [cycle_run]; exact finish)
    rw [cycle_run] at step
    have r : Replay (image base) s (innerCode (n+1)) (trace ++ seen) (runMultiply s (n+1)) :=
      earlier.append step
    exact ⟨_, r, r.event_count.trans (inner_code_count _)⟩

#print axioms inner_replay
end AES128GHASH.ARM64
