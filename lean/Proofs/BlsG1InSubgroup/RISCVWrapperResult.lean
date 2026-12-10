import Proofs.BlsG1InSubgroup.RISCVWrapperCode
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op scalar execute callerLeave caller_leave_execution)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core)

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

def boolWord (b : Bool) : BitVec 64 := if b then 1 else 0

def resultTail : List Op :=
  [scalar (.and 5 5 20) 4, scalar (.or 5 5 19) 4,
   scalar (.store .double 5 18 0) 4, scalar (.addi 10 0 0) 2]

theorem result_code : wrapperSpan 107 5 = .setIfZero 5 5 :: resultTail.map .core := by
  decide +kernel

structure ResultEffect (s out : CPU) (value : Bool) : Prop where
  memory : out.mem = s.mem.write64 (s.reg 18) (boolWord value)
  status : out.reg 10 = 0
  stack : out.reg 2 = s.reg 2
  pc : out.pc = s.pc + 18#64

theorem result_effect (s : CPU) (pInf goodX zeroY : Bool)
    (p : s.reg 19 = boolWord pInf) (x : s.reg 20 = boolWord goodX)
    (y : (s.reg 5 = 0#64) ↔ zeroY = true) :
    ResultEffect s (runDecoded (wrapperSpan 107 5) s) (pInf || (goodX && zeroY)) := by
  have word : ((if s.reg 5 = 0#64 then 1#64 else 0#64) &&& s.reg 20) ||| s.reg 19 =
      boolWord (pInf || (goodX && zeroY)) := by
    rw [p, x]
    simp only [y]
    cases pInf <;> cases goodX <;> cases zeroY <;> decide +kernel
  rw [result_code]
  change ResultEffect s (runDecoded (resultTail.map .core) ((Crypto.AES128CTR.RISCV64.Op.setIfZero 5 5).step s)) _
  rw [run_core]
  constructor <;> simp [resultTail, execute, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_put,
    Crypto.RISCV64.pc_advance, Crypto.RISCV64.memory_advance, BitVec.add_assoc]
  exact congrArg (s.mem.write64 (s.reg 18)) word

#print axioms result_effect

end Crypto.BlsG1InSubgroup.RISCV64
