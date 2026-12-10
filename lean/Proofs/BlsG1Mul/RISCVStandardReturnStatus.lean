import Proofs.BlsG1Mul.RISCVStandardReturnEffect

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

set_option maxRecDepth 16000
set_option maxHeartbeats 200000

private theorem execute_cons (head : Op) (tail : List Op) (s : CPU) :
    execute (head :: tail) s = execute tail (head.step s) := rfl

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by simp [execute, List.foldl_append]

private theorem reload_preserves_status (slots : List FrameSlot) (s : CPU)
    (notArg : ∀ x ∈ slots, x.register ≠ 10#5) :
    (execute (slots.map (fun slot => scalar (.load .double slot.register 2
      (Crypto.Poly1305.RISCV64.savedOffset 432 slot))
      (if (Crypto.Poly1305.RISCV64.savedOffset 432 slot).toNat < 512 then 2 else 4))) s).reg 10#5 = s.reg 10#5 := by
  induction slots generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have different := notArg x List.mem_cons_self
    have tail : ∀ y ∈ xs, y.register ≠ 10#5 := fun y hy => notArg y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons]
    rw [execute_cons]
    rw [ih _ tail]
    change ((s.advance _).put x.register _).reg 10#5 = s.reg 10#5
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (10#5 : Crypto.RISCV64.Reg) ≠ 0),
      if_neg (Ne.symm different), Crypto.RISCV64.reg_advance]

theorem release_preserves_status (s : CPU) : (execute release s).reg 10#5 = s.reg 10#5 := by
  have reloadOk : (execute reload s).reg 10#5 = s.reg 10#5 :=
    reload_preserves_status frameSlots s (by decide +kernel)
  have finishOk (t : CPU) : (execute finish t).reg 10#5 = t.reg 10#5 := by
    simp (config := {decide := true}) [finish, execute, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    change ((t.advance 4).put 2#5 (t.reg 2#5 + 544#64)).reg 10#5 = t.reg 10#5
    simp [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  rw [show release = reload ++ finish from rfl]
  rw [execute_append, finishOk, reloadOk]

#print axioms release_preserves_status
end Crypto.BlsG1Mul.Standard.RISCV64
