import Proofs.SHA512Block.RISCV64SeedLength

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg Instruction)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)

def SeedFrameRegister (r : Reg) : Prop :=
  r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 2#5

theorem reverseSetup_view (s : CPU) :
    let out := execute lengthReverseSetup s
    out.reg 7#5 = 0#64 ∧ out.reg 28#5 = s.reg 18#5 + 112#64 ∧ out.mem = s.mem ∧
      out.pc = s.pc + 6#64 ∧ ∀ r, SeedFrameRegister r → out.reg r = s.reg r := by
  simp (config := {decide := true}) [lengthReverseSetup, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, SeedFrameRegister, BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

private def computeDifference : Op := .core (.core (.sub 30 30 7))

private theorem difference_keeps (s : CPU) (r : Reg) (outside : SeedFrameRegister r) :
    (computeDifference.step s).reg r = s.reg r := by
  rcases outside with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [computeDifference, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step]

private theorem reverseAddresses_keeps (s : CPU) (r : Reg) (outside : SeedFrameRegister r) :
    (execute lengthReverseAddresses s).reg r = s.reg r := by
  let front := [scalar (.add 29 28 7) 4, scalar (.addi 30 0 7#64) 2]
  let tail := [scalar (.add 30 30 28) 2]
  have shape : lengthReverseAddresses = front ++ [computeDifference] ++ tail := rfl
  rw [shape, execute_append, execute_append]
  have partA (st : CPU) : (execute front st).reg r = st.reg r := by
    apply run_reg_kept
    rcases outside with rfl | rfl | rfl | rfl <;> decide +kernel
  have partB (st : CPU) : (execute [computeDifference] st).reg r = st.reg r := difference_keeps st r outside
  have partC (st : CPU) : (execute tail st).reg r = st.reg r := by
    apply run_reg_kept
    rcases outside with rfl | rfl | rfl | rfl <;> decide +kernel
  exact (partC _).trans ((partB _).trans (partA _))

private theorem reverseCycle_keeps (s : CPU) (r : Reg) (outside : SeedFrameRegister r) :
    (execute lengthReverseCycle s).reg r = s.reg r := by
  unfold lengthReverseCycle
  simp only [execute_append]
  have other (st : CPU) (d : Crypto.RISCV64.Addr) : (execute (lengthSwapBytes d) st).reg r = st.reg r := by
    apply run_reg_kept
    rcases outside with rfl | rfl | rfl | rfl <;> rfl
  have latch (st : CPU) : (execute lengthReverseLatch st).reg r = st.reg r := by
    apply run_reg_kept
    rcases outside with rfl | rfl | rfl | rfl <;> decide +kernel
  exact (latch _).trans ((other _ 8#64).trans ((other _ 0#64).trans (reverseAddresses_keeps s r outside)))

theorem reverseLength_keeps (s : CPU) (n : Nat) (r : Reg) (outside : SeedFrameRegister r) :
    (runLengthReverse s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih => exact (reverseCycle_keeps (runLengthReverse s n) r outside).trans ih

end Crypto.SHA512Block.RISCV64
