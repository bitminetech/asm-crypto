import Proofs.BlsG2Uncompress.RISCVEntry

set_option maxRecDepth 30000

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

inductive StatusSite where
  | parseHigh | parseLow | sqrt

def StatusSite.displacement : StatusSite → Addr
  | .parseHigh => 0xc8
  | .parseLow => 0xbe
  | .sqrt => 0x92

def StatusSite.branch (site : StatusSite) : Op := insn (.branch .ne 10 0 site.displacement) 2

def StatusSite.index : StatusSite → Nat
  | .parseHigh => 101
  | .parseLow => 105
  | .sqrt => 121

theorem status_code (site : StatusSite) : code[site.index]? = some site.branch := by
  cases site <;> decide +kernel

theorem reject_target (site : StatusSite) :
    BitVec.ofNat 64 (((riscvInstructions.take site.index).map Array.size).sum) + site.displacement =
      0x20e#64 := by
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
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, zero]
  all_goals split <;> simp_all [CPU.reg, CPU.advance]

#print axioms status_code
#print axioms reject_target
#print axioms route_status

end Crypto.BlsG2Uncompress.RISCV64
