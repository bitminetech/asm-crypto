import Proofs.BlsEthFastAggregateVerify.Infinity
import Proofs.BlsEthFastAggregateVerify.RISCVClose

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Empty

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.RISCV64 (CPU Addr Width reg_put reg_advance reg_zero pc_put pc_advance)

open Crypto.BlsG2Uncompress.RISCV64 (tailValue)
open Stages (insn)
private def firstBytes : List Op :=
  [.loadUnsignedWord 5 12 0, insn (.srli 5 5 8) 4,
   .loadUnsignedWord 6 12 4, insn (.slli 6 6 24) 4, insn (.or 5 5 6) 4]

private def foldWord (offset : Nat) : List Op :=
  [insn (.load .double 6 12 (BitVec.ofNat 64 offset)) 4, insn (.or 5 5 6) 4]

def tailScan : List Op := firstBytes ++ ([8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88].map foldWord).flatten

theorem tail_scan_code : (code.drop 41).take 27 = tailScan := by decide +kernel

structure Scanned (s t : CPU) : Prop where
  value : t.reg 5#5 = tailValue s.mem (s.reg 12#5)
  pc : t.pc = s.pc + 108#64
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 12#5 = s.reg 12#5
  output : t.reg 14#5 = s.reg 14#5
  header : t.reg 7#5 = s.reg 7#5
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5
  memory : t.mem = s.mem

set_option maxRecDepth 17000 in
set_option maxHeartbeats 11000000 in
theorem scan_tail (s : CPU) : Scanned s (execute tailScan s) := by
  constructor <;> simp (config := {decide := true}) [tailScan, foldWord, firstBytes, execute, insn, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Width.load, reg_put, pc_put, pc_advance, reg_advance, BitVec.add_assoc, tailValue]

#print axioms tail_scan_code
#print axioms scan_tail

end Crypto.BlsEthFastAggregateVerify.RISCV64.Empty
