import Proofs.Ed25519FePow.RISCV64FreshPublic

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp powerOutputCode)

private theorem keep_code (code : List Op) (s : CPU)
    (safe : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → code.all (fun op => decide (op.target ≠ some r)) = true)
    (r : Reg) (hr : r = 3#5 ∨ r = 4#5) : (execute code s).reg r = s.reg r :=
  execute_keeps_register _ _ _ (safe r hr)

private theorem keep_child (square : Bool) (s : CPU) (r : Reg) (h : r = 3#5 ∨ r = 4#5) :
    (mulOutput square s).reg r = s.reg r := by
  have args := keep_code (mulArgs square) s (by cases square <;> decide +kernel) r h
  have child := keep_code Crypto.Ed25519.FeMul.RISCV64.program (mulEntry square s) (by decide +kernel) r h
  exact child.trans args

set_option maxHeartbeats 900000 in
private theorem keep_probe (s : CPU) (r : Reg) (h : r = 3#5 ∨ r = 4#5) :
    (exponentProbe s).reg r = s.reg r := by
  rcases h with rfl | rfl <;>
    simp (config := {decide := true}) [exponentProbe, exponentTest, scalarNative, NativeOp.step,
      Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Op.step, scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write] <;> split <;> simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance]

attribute [local irreducible] mulOutput probed exponentProbe

private theorem keep_join (s : CPU) (r : Reg) (hr : r = 3#5 ∨ r = 4#5) :
    (joined s).reg r = s.reg r := by
  have front : (probed s).reg r = s.reg r := by
    rw [probed]
    exact (keep_probe (mulOutput true s) r hr).trans (keep_child true s r hr)
  unfold joined
  split
  · exact (keep_child false (probed s) r hr).trans front
  · exact (keep_code powerSquareCopy (probed s) (by decide +kernel) r hr).trans front

private theorem keep_round (s : CPU) (r : Reg) (hr : r = 3#5 ∨ r = 4#5) :
    (advanced s).reg r = s.reg r := by
  exact (exponentAdvance_keeps (joined s) r (by rcases hr with rfl | rfl <;> decide)).trans (keep_join s r hr)

theorem keep_iteration (s : CPU) (n : Nat) (r : Reg) (hr : r = 3#5 ∨ r = 4#5) :
    (iterate s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih => exact (keep_round (iterate s n) r hr).trans ih

theorem keep_return (s : CPU) (r : Reg) (hr : r = 3#5 ∨ r = 4#5) :
    (returned s).reg r = s.reg r :=
  (keep_code powerReturnCode (outputReady s) (by decide +kernel) r hr).trans
    (((outputReady_effect s).2.2.2 r (by rcases hr with rfl | rfl <;> decide)).trans
      (keep_code powerOutputCode s (by decide +kernel) r hr))

theorem keep_entry (s : CPU) (r : Reg) (hr : r = 3#5 ∨ r = 4#5) :
    (entered s).reg r = s.reg r := keep_code powerSetup s (by decide +kernel) r hr

end Crypto.Ed25519.FePow.RISCV64
