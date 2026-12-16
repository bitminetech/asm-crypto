import Proofs.BlsG2Mul.RISCVStandardBitReplay

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

theorem inspected_source (s : CPU) : (execute inspect s).reg 20#5 = s.reg 20#5 := by
  simp (config := {decide := true}) [inspect_exact, Crypto.P256.PointMul.RISCV64.inspect_exact,
    execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg]

theorem masked_frame (s : CPU) :
    (execute mask s).reg 20#5 = s.reg 20#5 ∧
    (execute mask s).reg 2#5 = s.reg 2#5 ∧
    (execute mask s).mem = s.mem ∧ (execute mask s).pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [mask_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

theorem bit_effect (s : CPU) (i : Fin 256) (index : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    let t := execute bitArgs s
    t.reg 28#5 = s.reg 2#5 + 288#64 ∧ t.reg 29#5 = s.reg 20#5 ∧
    t.reg 30#5 = 36#64 ∧
    t.reg 5#5 = (if (readLimbs s.mem (s.reg 18#5)).value.testBit i.val then -1#64 else 0#64) ∧
    t.mem = s.mem ∧ t.pc = s.pc + 34#64 := by
  have h := Crypto.P256.PointMul.RISCV64.inspect_effect s i index
  rw [← inspect_exact] at h
  have setup := setup_effect (execute mask (execute inspect s))
  have masked := masked_frame (execute inspect s)
  have source := inspected_source s
  have bit := inspect_effect s i index
  rw [bit_partition, execute_append, execute_append]
  refine ⟨?_, ?_, setup.2.2.1, ?_, ?_, ?_⟩
  · rw [setup.1, masked.2.1, h.frame.stack]
  · rw [setup.2.1, masked.1, source]
  · rw [setup.2.2.2.1, mask_effect, bit]
  · rw [setup.2.2.2.2.2.1, masked.2.2.1, h.memory]
  · rw [setup.2.2.2.2.2.2, masked.2.2.2, h.pc]
    bv_omega

#print axioms bit_effect
end Crypto.BlsG2Mul.Standard.RISCV64
