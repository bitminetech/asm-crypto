import Proofs.BlsG1Mul.RISCVStandardBitSelect

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

theorem bit_public {s t : CPU} (pc : s.pc = t.pc)
    (scalarPtr : s.reg 18#5 = t.reg 18#5) (counter : s.reg 19#5 = t.reg 19#5) :
    observations bitArgs s = observations bitArgs t := by
  have scalarBits : s.regs[18] = t.regs[18] := scalarPtr
  have counterBits : s.regs[19] = t.regs[19] := counter
  rw [bit_partition, inspect_exact, Crypto.P256.PointMul.RISCV64.inspect_exact, mask_exact, setup_exact]
  simp (config := {decide := true}) [observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, pc, scalarBits, counterBits]

theorem chosen_trace_public {s t : CPU} (pc : s.pc = t.pc)
    (scalarPtr : s.reg 18#5 = t.reg 18#5) (counter : s.reg 19#5 = t.reg 19#5)
    (stack : s.reg 2#5 = t.reg 2#5) (source : s.reg 20#5 = t.reg 20#5)
    (i : Fin 256) (si : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (ti : t.reg 19#5 = BitVec.ofNat 64 i.val) :
    observations bitArgs s ++ selectTrace (execute bitArgs s) 18 =
      observations bitArgs t ++ selectTrace (execute bitArgs t) 18 := by
  have a := bit_effect s i si
  have b := bit_effect t i ti
  have p : (execute bitArgs s).pc = (execute bitArgs t).pc := by rw [a.2.2.2.2.2, b.2.2.2.2.2, pc]
  have dst : (execute bitArgs s).reg 28#5 = (execute bitArgs t).reg 28#5 := by rw [a.1, b.1, stack]
  have src : (execute bitArgs s).reg 29#5 = (execute bitArgs t).reg 29#5 := by rw [a.2.1, b.2.1, source]
  rw [bit_public pc scalarPtr counter, select_trace_public p dst src a.2.2.1 b.2.2.1 18 (by decide)]

#print axioms bit_public
#print axioms chosen_trace_public
end Crypto.BlsG1Mul.Standard.RISCV64
