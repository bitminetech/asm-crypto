import Proofs.BlsG1InSubgroup.RISCVWrapperRetirement

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions riscvCalls
  riscvMulPointDelta riscvMulFieldDelta riscvAddFieldDelta)
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op runDecoded DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def linkedCall (target : Int) (off : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (target - off)))))

private def calls : List (Nat × Int) :=
  riscvCalls.zip (X86_64.callTargets riscvMulPointDelta riscvMulFieldDelta riscvAddFieldDelta)

theorem calls_checked : ∀ site ∈ calls,
    checkFragment riscvInstructions site.1 [linkedCall site.2 site.1] = true := by
  decide +kernel

theorem call_effect (s : CPU) (base : Addr) (target : Int) (off : Nat)
    (pc : s.pc = base + BitVec.ofNat 64 off) :
    let out := runDecoded [linkedCall target off] s
    out.pc = base + BitVec.ofInt 64 target ∧ out.reg 1 = base + BitVec.ofNat 64 (off + 4) ∧
      out.reg 2 = s.reg 2 ∧ out.reg 10 = s.reg 10 ∧ out.reg 11 = s.reg 11 ∧
      out.reg 12 = s.reg 12 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [linkedCall, runDecoded, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, pc, BitVec.ofNat_add]
  all_goals bv_omega

theorem call_data (s : CPU) (target : Int) (off : Nat) :
    DataGrants [linkedCall target off] s := by
  simp [DataGrants, linkedCall, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses]

#print axioms calls_checked
#print axioms call_effect
#print axioms call_data

end Crypto.BlsG1InSubgroup.RISCV64
