import Proofs.BlsG1Mul.RISCVStandardCopyReplay

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

theorem copy_public {s t : CPU} (pc : s.pc = t.pc)
    (dst : s.reg 30#5 = t.reg 30#5) (src : s.reg 29#5 = t.reg 29#5) :
    observations roundCopy s = observations roundCopy t := by
  have d : s.regs[30] = t.regs[30] := dst
  have a : s.regs[29] = t.regs[29] := src
  simp (config := {decide := true}) [copy_exact.2, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, pc, d, a]

theorem copy_trace_public {s t : CPU} (pc : s.pc = t.pc)
    (dst : s.reg 30#5 = t.reg 30#5) (src : s.reg 29#5 = t.reg 29#5)
    (countS : s.reg 7#5 = 18#64) (countT : t.reg 7#5 = 18#64)
    (n : Nat) (bound : n ≤ 18) : copyTrace s n = copyTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ps := copy_prefix_registers s countS n (by omega)
    have pt := copy_prefix_registers t countT n (by omega)
    have samepc : (copyPrefix s n).pc = (copyPrefix t n).pc := by rw [ps.pc, pt.pc, pc]
    have samedst := ps.dest.trans (congrArg (fun p => p + BitVec.ofNat 64 (8 * n)) dst |>.trans pt.dest.symm)
    have samesrc := ps.source.trans (congrArg (fun p => p + BitVec.ofNat 64 (8 * n)) src |>.trans pt.source.symm)
    change copyTrace s n ++ observations roundCopy (copyPrefix s n) =
      copyTrace t n ++ observations roundCopy (copyPrefix t n)
    rw [ih (by omega), copy_public samepc samedst samesrc]

#print axioms copy_public
#print axioms copy_trace_public
end Crypto.BlsG1Mul.Standard.RISCV64
