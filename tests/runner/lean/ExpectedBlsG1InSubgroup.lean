import Proofs.BlsG1InSubgroupEqual

set_option maxRecDepth 22000

namespace Crypto.BlsG1InSubgroup.ARM64
open Crypto
open Crypto.Baseline
open Crypto.BlsG1InSubgroup.ARM64
example : Stateless.Equal specification.requirements := bls_g1_in_subgroup.equal
example {base : BitVec 64} (c : Call base) (out : Arm64.State) (h : Result c out) :
    out.mem.read64 (c.cpu.readReg64 .x1) =
      BlsG1Add.ARM64.boolWord
        (EthLib.Cryptography.Bls.G1.inSubgroup
          (BlsG1Double.decode (BlsG1Double.readPoint c.cpu.mem (c.cpu.readReg64 .x0)))) :=
  h.reply
#print axioms bls_g1_in_subgroup.equal
example (base : BitVec 64) (cpu : Arm64.State)
    (resources : InitialResources base (BlsFp12Mul.ARM64.view (scopeAt base cpu) cpu))
    (aligned : (cpu.readReg64 .lr).toNat % 4 = 0) : Call base :=
  ⟨cpu, resources, aligned⟩
end Crypto.BlsG1InSubgroup.ARM64

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto
open Crypto.Baseline
open Crypto.BlsG1InSubgroup.RISCV64

example : Stateless.Equal specification.requirements := bls_g1_in_subgroup.equal

example {base : BitVec 64} (c : Call base) (out : Crypto.RISCV64.CPU)
    (result : specification.result c out) :
    out.mem.read64 (c.cpu.reg 11#5) =
      boolWord (EthLib.Cryptography.Bls.G1.inSubgroup c.point) :=
  result.result

example {base : BitVec 64} (c : Call base) :
    BlsG1Double.pointValue c.cpu.mem (c.cpu.reg 10#5) =
      BlsG1Double.coordinates c.point :=
  c.entry.point

example {base : BitVec 64} (c : Call base) (out : Crypto.RISCV64.CPU)
    (result : specification.result c out) :
    out.reg 10#5 = 0#64 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
      out.pc = c.cpu.reg 1#5 ∧ out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨result.status,result.stack,result.returnPC,result.gp,result.tp⟩

#print axioms bls_g1_in_subgroup.equal
end Crypto.BlsG1InSubgroup.RISCV64

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto Crypto.Baseline
open Crypto.BlsG1InSubgroup.X86_64

example : Stateless.Equal specification.requirements := bls_g1_in_subgroup.equal

example {base : BitVec 64} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.mem.readSize .q (c.invocation.cpu.regs.get .rsi) =
      boolWord (EthLib.Cryptography.Bls.G1.inSubgroup
        (BlsG1Double.decode
          (BlsG1Double.readPoint (Crypto.X86_64.byteView c.invocation.cpu.mem)
            (c.invocation.cpu.regs.get .rdi)))) :=
  h.reply

example {base : BitVec 64} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0#64 ∧
      out.regs.get .rsp = c.invocation.cpu.regs.get .rsp + 8#64 ∧
      out.rip = c.invocation.cpu.mem.readSize .q (c.invocation.cpu.regs.get .rsp) ∧
      Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.invocation.cpu :=
  ⟨h.status,h.stack,h.returns,h.platform⟩

#print axioms bls_g1_in_subgroup.equal
end Crypto.BlsG1InSubgroup.X86_64
