import Proofs.BlsG1Uncompress.RISCVEntry

set_option maxRecDepth 30000

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

inductive StatusSite where
  | parse | sqrt

def StatusSite.displacement : StatusSite → Addr
  | .parse => 0xc6
  | .sqrt => 0x98

def StatusSite.branch (site : StatusSite) : Op := insn (.branch .ne 10 0 site.displacement) 2

theorem status_code (site : StatusSite) : [site.branch] <:+: code := by
  cases site <;> decide +kernel

structure StatusRouted (site : StatusSite) (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if s.reg 10#5 = 0#64 then 2#64 else site.displacement)
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  header : t.reg 19#5 = s.reg 19#5
  memory : t.mem = s.mem

theorem route_status (site : StatusSite) (s : CPU) : StatusRouted site s (execute [site.branch] s) := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  cases site <;> constructor <;>
    simp (config := {decide := true}) [StatusSite.branch, StatusSite.displacement, execute, insn,
      Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, reg_put, pc_put, pc_advance,
      reg_advance, zero]
  all_goals split <;> simp_all [CPU.reg, CPU.put, CPU.advance]

end Crypto.BlsG1Uncompress.RISCV64
