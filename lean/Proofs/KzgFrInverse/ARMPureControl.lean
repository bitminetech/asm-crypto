import Proofs.KzgFrInverse.ARMControl
import Proofs.ARM64.LinkedExecution

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (PureOperation)
open Crypto.ChaCha20.ARM64 (execute)

theorem shift_pure : PureOperation shiftWord where
  noAccess := by intro s; simp [dataAccesses, shiftWord]
  keepsMemory := by intro s; rw [shift_effect]; rfl
  projects := by intro s; cases s; rfl
  keepsPlatform := by intro s; rw [shift_effect]; cases s; rfl

theorem test_bit_effect (jumpWhen : Bool) (d : Word) (s : State) :
    execute (.tbz .W32 jumpWhen .x10 0 d) s =
      if (s.readReg64 .x10).getLsbD 0 == jumpWhen then s.setPC (s.pc + d)
      else s.advancePC := by
  change (if (s.readReg64 .x10).getLsbD 0 == jumpWhen then s.setPC (s.pc + d) else s.advancePC) = _
  rfl

theorem test_bit_pure (jumpWhen : Bool) (d : Word) : PureOperation (.tbz .W32 jumpWhen .x10 0 d) where
  noAccess := by intro s; simp [dataAccesses]
  keepsMemory := by intro s; rw [test_bit_effect]; split <;> rfl
  projects := by
    intro s
    rw [test_bit_effect, test_bit_effect, projection_read64, projection_pc]
    split <;> cases s <;> rfl
  keepsPlatform := by intro s; rw [test_bit_effect]; split <;> cases s <;> rfl

end Crypto.Kzg.FrInverse.ARM64
