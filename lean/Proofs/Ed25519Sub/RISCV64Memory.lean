import Proofs.Ed25519Sub.RISCV64Serial
import Proofs.Curve25519Sub.RISCV64Fold
import Proofs.X25519Add.RISCV64Serial

namespace Crypto.Ed25519.Sub.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.RISCV64 (scalar frame resultWords memoryWords writeWords)
open Crypto.Poly1305.RISCV64 (Op execute)

set_option maxRecDepth 8192 in
theorem load_effect (s : CPU) :
    let out := execute loads s
    resultWords out = memoryWords s (s.reg 10#5) ∧ out.reg 29#5 = 0 ∧
      frame s out [13, 14, 15, 16, 29] := by
  have unchanged : frame s (execute loads s) [13, 14, 15, 16, 29] := by
    refine ⟨?_, ?_⟩
    · simp [loads, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load]
    · intro r outside
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
      change r ≠ 13#5 ∧ r ≠ 14#5 ∧ r ≠ 15#5 ∧ r ≠ 16#5 ∧ r ≠ 29#5 at outside
      by_cases zero : r = 0#5
      · subst r
        exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · simp [loads, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
          Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
          zero, outside.1, outside.2.1, outside.2.2.1, outside.2.2.2.1, outside.2.2.2.2]
  refine ⟨?_, ?_, unchanged⟩ <;>
    simp (config := {decide := true}) [loads, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      resultWords, memoryWords]

set_option maxRecDepth 8192 in
theorem stores_effect (s : CPU) :
    let out := execute (stores ++ [scalar (.addi 10 0 0) 2, scalar .ret 2]) s
    out.mem = writeWords s (s.reg 12#5) (resultWords s) ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧ out.reg 10#5 = 0 := by
  simp (config := {decide := true}) [stores, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    writeWords, resultWords]
  simp [Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.write]

end Crypto.Ed25519.Sub.RISCV64
