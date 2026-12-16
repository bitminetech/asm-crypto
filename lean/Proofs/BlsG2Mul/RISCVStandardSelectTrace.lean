import Proofs.BlsG2Mul.RISCVStandardSelectReplay

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

theorem select_public {s t : CPU} (pc : s.pc = t.pc)
    (dst : s.reg 28#5 = t.reg 28#5) (src : s.reg 29#5 = t.reg 29#5) :
    observations selectRound s = observations selectRound t := by
  have d : s.regs[28] = t.regs[28] := dst
  have a : s.regs[29] = t.regs[29] := src
  simp (config := {decide := true}) [select_exact, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, pc, d, a]

theorem select_trace_public {s t : CPU} (pc : s.pc = t.pc)
    (dst : s.reg 28#5 = t.reg 28#5) (src : s.reg 29#5 = t.reg 29#5)
    (countS : s.reg 30#5 = 36#64) (countT : t.reg 30#5 = 36#64)
    (n : Nat) (bound : n ≤ 36) : selectTrace s n = selectTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ps := prefix_registers s countS n (by omega)
    have pt := prefix_registers t countT n (by omega)
    have samepc : (selectPrefix s n).pc = (selectPrefix t n).pc := by rw [ps.pc, pt.pc, pc]
    have samedst := ps.dest.trans (congrArg (fun p => p + BitVec.ofNat 64 (8 * n)) dst |>.trans pt.dest.symm)
    have samesrc := ps.source.trans (congrArg (fun p => p + BitVec.ofNat 64 (8 * n)) src |>.trans pt.source.symm)
    change selectTrace s n ++ observations selectRound (selectPrefix s n) =
      selectTrace t n ++ observations selectRound (selectPrefix t n)
    rw [ih (by omega), select_public samepc samedst samesrc]

#print axioms select_public
#print axioms select_trace_public
end Crypto.BlsG2Mul.Standard.RISCV64
