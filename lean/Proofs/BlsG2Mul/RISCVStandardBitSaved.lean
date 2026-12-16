import Proofs.BlsG2Mul.RISCVStandardBitSelect


namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

attribute [local irreducible] Crypto.BlsG2MulProfileImage.riscvInstructions doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure LoopRegisters (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5
  result : t.reg 9#5 = s.reg 9#5
  scalar : t.reg 18#5 = s.reg 18#5
  index : t.reg 19#5 = s.reg 19#5
  point : t.reg 20#5 = s.reg 20#5
  literal : t.reg 21#5 = s.reg 21#5

theorem bit_saved (s : CPU) :
    let t := execute bitArgs s
    t.reg 2#5 = s.reg 2#5 ∧ t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧ t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧ t.reg 21#5 = s.reg 21#5 := by
  simp (config := {decide := true}) [bit_partition, inspect_exact,
    Crypto.P256.PointMul.RISCV64.inspect_exact, mask_exact, setup_exact,
    execute, List.foldl_append, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg]

theorem chosen_saved (s : CPU) (i : Fin 256) (index : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    LoopRegisters s (chosen s) := by
  let mid := execute bitArgs s
  have bit := bit_effect s i index
  have regs := prefix_registers mid bit.2.2.1 36 (by decide)
  have prior := bit_saved s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (regs.frame 2#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans prior.1
  · exact (regs.frame 9#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans prior.2.1
  · exact (regs.frame 18#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans prior.2.2.1
  · exact (regs.frame 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans prior.2.2.2.1
  · exact (regs.frame 20#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans prior.2.2.2.2.1
  · exact (regs.frame 21#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans prior.2.2.2.2.2

#print axioms bit_saved
#print axioms chosen_saved
end Crypto.BlsG2Mul.Standard.RISCV64
