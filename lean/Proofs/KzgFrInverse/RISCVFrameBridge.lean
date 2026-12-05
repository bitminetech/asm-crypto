import Proofs.KzgFrInverse.RISCVReturn
import Proofs.X25519Invert.RISCV64Fragments
import Proofs.HMACSHA256.RISCV64FrameTrace

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.RISCV64 (HmacRoutine)
open Crypto.X25519.Invert.RISCV64 (Op)

def liftFrame (op : Crypto.HMACSHA256.RISCV64.Op) : Op :=
  .core (.core (.core (.core op)))

private theorem lift_frame_run (ops : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    run (ops.map liftFrame) s = Crypto.HMACSHA256.RISCV64.runOps ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact ih (op.step s)

set_option maxRecDepth 8192 in
theorem entered_frame_matches (s : CPU) :
    framed 0 s = Crypto.HMACSHA256.RISCV64.enteredFrame .key s ∧
    framed 64 s = Crypto.HMACSHA256.RISCV64.enteredFrame .entry s := by
  have enter (r : HmacRoutine) (n : Nat)
      (same : frame n = (Crypto.HMACSHA256.RISCV64.enterCode r).map liftFrame) :
      framed n s = Crypto.HMACSHA256.RISCV64.enteredFrame r s := by
    rw [← frame_effect, same, lift_frame_run]
    have original := Crypto.HMACSHA256.RISCV64.enter_frame r s
    unfold Crypto.HMACSHA256.RISCV64.runRange at original
    rw [Crypto.HMACSHA256.RISCV64.entered_decoded] at original
    exact Option.some.inj original
  exact ⟨enter .key 0 (by decide +kernel), enter .entry 64 (by decide +kernel)⟩

set_option maxRecDepth 8192 in
theorem restored_frame_matches (s : CPU) :
    afterFrame 0 s = Crypto.HMACSHA256.RISCV64.restoredFrame .key s ∧
    afterFrame 64 s = Crypto.HMACSHA256.RISCV64.restoredFrame .entry s := by
  have restore (r : HmacRoutine) (n : Nat)
      (same : epilogue n = (Crypto.HMACSHA256.RISCV64.returnCode r).map liftFrame) :
      afterFrame n s = Crypto.HMACSHA256.RISCV64.restoredFrame r s := by
    rw [← frame_exit, same, lift_frame_run]
    have original := Crypto.HMACSHA256.RISCV64.return_frame r s
    unfold Crypto.HMACSHA256.RISCV64.runRange at original
    rw [Crypto.HMACSHA256.RISCV64.returned_decoded] at original
    exact Option.some.inj original
  exact ⟨restore .key 0 (by decide +kernel), restore .entry 64 (by decide +kernel)⟩

private theorem observations_lift (ops : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    Crypto.X25519.Invert.RISCV64.observations (ops.map liftFrame) s =
      Crypto.HMACSHA256.RISCV64.runOpsEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change op.accesses s :: Crypto.X25519.Invert.RISCV64.observations (tail.map liftFrame) (op.step s) = _
    rw [ih]
    rfl

theorem entered_frame_observations (s : CPU) :
    Crypto.X25519.Invert.RISCV64.observations (frame 0) s =
      Crypto.HMACSHA256.RISCV64.prologueEvents .key s.pc (s.reg 2#5) ∧
    Crypto.X25519.Invert.RISCV64.observations (frame 64) s =
      Crypto.HMACSHA256.RISCV64.prologueEvents .entry s.pc (s.reg 2#5) := by
  have emit (r : HmacRoutine) (n : Nat)
      (same : frame n = (Crypto.HMACSHA256.RISCV64.enterCode r).map liftFrame) :
      Crypto.X25519.Invert.RISCV64.observations (frame n) s =
        Crypto.HMACSHA256.RISCV64.prologueEvents r s.pc (s.reg 2#5) := by
    rw [same, observations_lift, Crypto.HMACSHA256.RISCV64.enter_events]
  exact ⟨emit .key 0 (by decide +kernel), emit .entry 64 (by decide +kernel)⟩

theorem restored_frame_observations (s : CPU) :
    Crypto.X25519.Invert.RISCV64.observations (epilogue 0) s =
      Crypto.HMACSHA256.RISCV64.epilogueEvents .key s.pc (s.reg 2#5) ∧
    Crypto.X25519.Invert.RISCV64.observations (epilogue 64) s =
      Crypto.HMACSHA256.RISCV64.epilogueEvents .entry s.pc (s.reg 2#5) := by
  have emit (r : HmacRoutine) (n : Nat)
      (same : epilogue n = (Crypto.HMACSHA256.RISCV64.returnCode r).map liftFrame) :
      Crypto.X25519.Invert.RISCV64.observations (epilogue n) s =
        Crypto.HMACSHA256.RISCV64.epilogueEvents r s.pc (s.reg 2#5) := by
    rw [same, observations_lift, Crypto.HMACSHA256.RISCV64.return_events]
  exact ⟨emit .key 0 (by decide +kernel), emit .entry 64 (by decide +kernel)⟩

end Crypto.Kzg.FrInverse.RISCV64
