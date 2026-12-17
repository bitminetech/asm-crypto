import Proofs.BlsG2Uncompress.RISCVEntry

set_option maxRecDepth 30000

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def parserSetup (high : Bool) : List Op :=
  [address 10 2 (if high then 288 else 336), address 11 2 (if high then 48 else 0)]

theorem parser_setup_code (high : Bool) :
    (code.drop (if high then 98 else 102)).take 2 = parserSetup high := by
  cases high <;> decide +kernel

structure ParserSetup (high : Bool) (s t : CPU) : Prop where
  source : t.reg 10#5 = s.reg 2#5 + (if high then 288#64 else 336#64)
  destination : t.reg 11#5 = s.reg 2#5 + (if high then 48#64 else 0#64)
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  header : t.reg 19#5 = s.reg 19#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 4#64

theorem parser_setup_effect (high : Bool) (s : CPU) : ParserSetup high s (execute (parserSetup high) s) := by
  cases high <;> constructor <;> simp (config := {decide := true}) [parserSetup, execute, address, move,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, reg_put, reg_advance, pc_put, pc_advance,
    BitVec.add_assoc]

#print axioms parser_setup_code
#print axioms parser_setup_effect

end Crypto.BlsG2Uncompress.RISCV64
