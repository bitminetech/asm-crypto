import Proofs.BlsG1Mul.RISCVStandardCallSetup

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute)
open Crypto.RISCV64.Linked (checkFragment)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def linkedCall (target : Int) (offset : Nat) : Op :=
  .core (.core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (target - offset))))))

theorem calls_exact :
    doubleCall = [linkedCall Crypto.BlsG1MulProfileImage.riscvDoubleDelta 82] ∧
    addCall = [linkedCall Crypto.BlsG1MulProfileImage.riscvAddDelta 184] ∧
    finalCall = [linkedCall Crypto.BlsG1MulProfileImage.riscvAddDelta 200] := by decide +kernel

theorem call_effect (s : CPU) (base : Addr) (target : Int) (off : Nat)
    (pc : s.pc = base + BitVec.ofNat 64 off) :
    let t := execute [linkedCall target off] s
    t.pc = base + BitVec.ofInt 64 target ∧ t.reg 1#5 = base + BitVec.ofNat 64 (off + 4) ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.reg 10#5 = s.reg 10#5 ∧ t.reg 11#5 = s.reg 11#5 ∧
    t.reg 12#5 = s.reg 12#5 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [linkedCall, execute, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, pc, BitVec.ofNat_add]
  all_goals bv_omega

#print axioms calls_exact
#print axioms call_effect
end Crypto.BlsG1Mul.Standard.RISCV64
