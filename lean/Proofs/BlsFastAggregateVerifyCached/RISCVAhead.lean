import Proofs.BlsFastAggregateVerifyCached.RISCVSetup

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def addresses : List Op := [
  scalar (.load .double 6 19 8) 4, .core (.mul false 25 5 6),
  scalar (.add 25 25 9) 2, scalar (.addi 6 0 152) 4, .core (.mul false 26 5 6),
  scalar (.load .double 6 19 16) 4, scalar (.add 26 26 6) 2, scalar (.add 26 26 19) 2]

theorem addresses_checked : checkFragment 180 addresses = true := by decide +kernel

def inputAt (s : CPU) := BitVec.ofNat 64 ((s.reg 5#5).toNat * (s.mem.read64 (s.reg 19#5 + 8#64)).toNat) +
    s.reg 9#5
def slotAt (s : CPU) := BitVec.ofNat 64 ((s.reg 5#5).toNat * 152) +
    s.mem.read64 (s.reg 19#5 + 16#64) + s.reg 19#5

structure Located (s t : CPU) : Prop where
  pc : t.pc = s.pc + 26#64
  memory : t.mem = s.mem
  stack : t.reg 2#5 = s.reg 2#5
  index : t.reg 18#5 = s.reg 18#5
  cache : t.reg 19#5 = s.reg 19#5
  stop : t.reg 20#5 = s.reg 20#5
  keys : t.reg 9#5 = s.reg 9#5
  input : t.reg 25#5 = inputAt s
  entry : t.reg 26#5 = slotAt s
  r3 : t.reg 3#5 = s.reg 3#5
  r4 : t.reg 4#5 = s.reg 4#5
  r21 : t.reg 21#5 = s.reg 21#5
  r22 : t.reg 22#5 = s.reg 22#5
  r23 : t.reg 23#5 = s.reg 23#5
  r24 : t.reg 24#5 = s.reg 24#5

theorem address_effect (s : CPU) : Located s (execute addresses s) := by
  constructor <;> simp (config := {decide := true}) [addresses,inputAt,slotAt,execute,scalar,Op.step,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.load,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]

#print axioms addresses_checked
#print axioms address_effect

end Crypto.BlsFastAggregateVerifyCached.RISCV64
