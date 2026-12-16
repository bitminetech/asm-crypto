import Proofs.KzgEvalToCoeffEqual
import Proofs.KzgEvalToCoeff.ARMFPCR

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open Crypto.Kzg.EvalToCoeff
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.RootsOfUnity (Prefix)
open EthLib.Cryptography.Kzg (polynomialEvalToCoeff)

example (poly : List Nat) :
    reference poly = (polynomialEvalToCoeff (poly.map decodeValue).toArray).toList.map encodeValue := rfl

namespace Crypto.Kzg.EvalToCoeff.ARM64

example : Crypto.Baseline.Stateless.Equal (kzg_eval_to_coeff.requirements) := kzg_eval_to_coeff.equal
example : stepBound = 64437107 := by decide +kernel

example (s : Arm64.State) : (frame s).bytes = 464 := rfl

example {base} (s out : Arm64.State) (r : Result base s out) :
    out.readReg64 .x0 = 0 ∧
    words (poly s) out.mem 0 4096 = reference (words (poly s) s.mem 0 4096) ∧
    Prefix out.mem (table s).base 4096 4096 ∧
    out.pc = s.readReg64 .lr :=
  ⟨r.status, r.value.coefficients, r.value.roots, r.returns⟩

end Crypto.Kzg.EvalToCoeff.ARM64

namespace Crypto.Kzg.EvalToCoeff.X86_64

example : Crypto.Baseline.Stateless.Equal (kzg_eval_to_coeff.requirements .baseline) := kzg_eval_to_coeff.equal .baseline
example : stepBound .baseline = 81206549 := by decide +kernel
example : Crypto.Baseline.Stateless.Equal (kzg_eval_to_coeff.requirements .sha) := kzg_eval_to_coeff.equal .sha
example : stepBound .sha = 81206549 := by decide +kernel

example (s : X86.Cpu) : (frame s).bytes + 8 = 400 := rfl

example {profile base} (s out : X86.Cpu) (r : Result profile base s out) :
    out.regs.get .rax = 0 ∧
    words (poly s) (Crypto.X86_64.byteView out.mem) 0 4096 = reference (words (poly s) (Crypto.X86_64.byteView s.mem) 0 4096) ∧
    Prefix (Crypto.X86_64.byteView out.mem) (table s).base 4096 4096 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 :=
  ⟨r.status, r.value.coefficients, r.value.roots, r.link, r.stack⟩

end Crypto.Kzg.EvalToCoeff.X86_64

namespace Crypto.Kzg.EvalToCoeff.RISCV64

example : Crypto.Baseline.Stateless.Equal (kzg_eval_to_coeff.requirements) := kzg_eval_to_coeff.equal
example : stepBound = 119183637 := by decide +kernel

example (s : Crypto.RISCV64.CPU) : (frame s).bytes = 592 := rfl

example {base} (s out : Crypto.RISCV64.CPU) (r : Result base s out) :
    out.reg 10#5 = 0 ∧
    words (poly s) out.mem 0 4096 = reference (words (poly s) s.mem 0 4096) ∧
    Prefix out.mem (table s).base 4096 4096 ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  ⟨r.status, r.value.coefficients, r.value.roots, r.link, r.stack⟩

example {base} (c : Call base) (env : Environment base c.cpu) (es : List (List Crypto.RISCV64.Access))
    (out : Crypto.RISCV64.CPU) (h : specification.scheduled c env es out) :
    SailExecution c env es out := h

end Crypto.Kzg.EvalToCoeff.RISCV64
