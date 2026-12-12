import Proofs.Ed25519Hash.ARM64PrefixCopy

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted fragment_replay)

def prefixInstructions : Nat → List Instr
  | 0 => []
  | n + 1 => prefixInstructions n ++ copyBody

theorem prefixInstructions_permitted (n : Nat) :
    (prefixInstructions n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have permitted := checkStraightLine_permitted (wrapper_decodes .unix).2.2.1
    simp [prefixInstructions, ih, permitted]

theorem prefixInstructions_count (n : Nat) : (prefixInstructions n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixInstructions, ih, copyBody, Nat.mul_succ]

theorem copyPrefix_replay (profile : LinkProfile) (base : BitVec 64) (s : State)
    (words n : Nat) (ready : PrefixPlacement s words) (fit : n ≤ words)
    (loaded : (linkedProgram profile base).CodeLoaded s.mem)
    (pc : s.pc = base + 48#64) (running : s.status = .Running) :
    ∃ events : List InstructionObservation,
      Replay (linkedProgram profile base) s (prefixInstructions n) events (copyPrefix s n) ∧
        events.length = 4 * n := by
  induction n with
  | zero => exact ⟨[], .nil _ running, rfl⟩
  | succ n ih =>
    obtain ⟨events, before, _⟩ := ih (by omega)
    let mid := copyPrefix s n
    have shape := prefix_effect s words ready n (by omega)
    have atLoop : mid.pc = base + BitVec.ofNat 64 48 := by
      rw [shape.pc, if_pos (by omega : n < words), pc]
    have text := before.keeps_code (prefixInstructions_permitted _) loaded
    have after := prefix_effect s words ready (n + 1) fit
    have live : (runDecoded copyBody mid).status = .Running := after.status.trans running
    obtain ⟨body, step⟩ := fragment_replay (wrapper_decodes profile).2.2.1 atLoop text live
    have all := before.append step
    exact ⟨events ++ body, all, all.event_count.trans (prefixInstructions_count (n + 1))⟩

end Crypto.Ed25519.Hash.ARM64
