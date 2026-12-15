import Proofs.BlsKeyCacheFill.RISCVLocate
import Proofs.BlsKeyCacheFill.Comparison
namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem compare_bytes :
    compareStart = [scalar (.addi 29 26 8) 4,scalar (.add 30 0 25) 2,
      scalar (.addi 7 0 6) 2, scalar (.addi 5 0 0) 2] ∧
    compareWord = [scalar (.load .double 6 29 0) 4, scalar (.load .double 28 30 0) 4,
      scalar (.xor 6 6 28) 4,scalar (.or 5 5 6) 4,scalar (.addi 29 29 8) 2,scalar (.addi 30 30 8) 2,
      scalar (.addi 7 7 (-1#64)) 2,scalar (.branch .ne 7 0 (-22#64)) 4] ∧
    compareEnd = [scalar (.branch .eq 5 0 84) 4] := by decide +kernel

def tag (s : CPU) := s.mem.read64 (s.reg 26#5)

theorem status_effect (s : CPU) :
    execute statusGate s =
      (s.advance (if tag s = 0#64 then 48 else 8)).put 5#5 (tag s) := by
  by_cases h : s.mem.read64 s.regs[26] = 0#64
  all_goals simp (config := {decide := true}) [statusGate,tag,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Branch.taken,CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,h]

end Crypto.BlsKeyCacheFill.RISCV64
