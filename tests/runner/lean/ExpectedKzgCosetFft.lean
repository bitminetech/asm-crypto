import Proofs.KzgCosetFftEqual
import Proofs.KzgCosetFft.ARMFPCR

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open Crypto.Kzg.CosetFft
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open Crypto.Kzg.BatchInverse (words)
open EthLib.Cryptography.Kzg (cosetFftField)

example (values roots : List Nat) (inverse : Bool) :
    reference values roots inverse =
      (cosetFftField (values.map decodeValue).toArray (roots.map decodeValue).toArray inverse).toList.map encodeValue := rfl

namespace Crypto.Kzg.CosetFft.ARM64

example : Crypto.Baseline.Stateless.Equal (kzg_coset_fft.requirements) := kzg_coset_fft.equal

example (s : Arm64.State) : (frame s).bytes = 256 := rfl

example (s : Arm64.State) : stepBound s = (let k := degree s; 28 + (459 * 2^k + 29) + (25 + (8 + 2^k * 24) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 367) + 16)) := by
  have f (k : Nat) : Crypto.Kzg.Fft.ARM64.instructionBound k = 25 + (8 + 2^k * 24) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 367) + 16 := by
    change 25 + (8 + 2^k * 24) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * Crypto.Kzg.Fft.ARM64.Joint.limit) + 16 = _
    rw [show Crypto.Kzg.Fft.ARM64.Joint.limit = 367 by decide +kernel]
  unfold stepBound bound
  cases backward s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, f]
  all_goals unfold Crypto.Kzg.ShiftVals.ARM64.instructionBound
  all_goals first | rfl | exact Nat.add_right_comm _ _ _

example {base} (s out : Arm64.State) (r : Result base s out) :
    out.readReg64 .x0 = 0 ∧
    words (poly s) out.mem 0 (args s).n =
      reference (words (poly s) s.mem 0 (args s).n)
        (words (table s) s.mem 0 (args s).n) (backward s) ∧
    out.pc = s.readReg64 .lr :=
  ⟨r.status, r.value, r.returns⟩

end Crypto.Kzg.CosetFft.ARM64

namespace Crypto.Kzg.CosetFft.X86_64

example : Crypto.Baseline.Stateless.Equal (kzg_coset_fft.requirements .baseline) := kzg_coset_fft.equal .baseline
example : Crypto.Baseline.Stateless.Equal (kzg_coset_fft.requirements .sha) := kzg_coset_fft.equal .sha

example (s : X86.Cpu) : (frame s).bytes + 8 = 280 := rfl

example (s : X86.Cpu) : stepBound s = (let k := degree s; 30 + (601 * 2^k + 32) + (25 + (25 + 2^k * (17 + 8*k + 32)) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 440) + 16)) := by
  have f (k : Nat) : Crypto.Kzg.Fft.X86_64.instructionBound k = 25 + (25 + 2^k * (17 + 8*k + 32)) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 440) + 16 := by
    change 25 + (25 + 2^k * (17 + 8*k + 32)) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * Crypto.Kzg.Fft.X86_64.Joint.limit) + 16 = _
    rw [show Crypto.Kzg.Fft.X86_64.Joint.limit = 440 by decide +kernel]
  unfold stepBound bound
  cases backward s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, f]
  all_goals
    unfold Crypto.Kzg.ShiftVals.X86_64.stepBound
    rw [show Crypto.Kzg.ShiftVals.X86_64.stepLength = 601 by decide +kernel]
  all_goals first | rfl | exact Nat.add_right_comm _ _ _

example {profile base} (s out : X86.Cpu) (r : Result profile base s out) :
    out.regs.get .rax = 0 ∧
    words (poly s) (Crypto.X86_64.byteView out.mem) 0 (args s).n =
      reference (words (poly s) (Crypto.X86_64.byteView s.mem) 0 (args s).n)
        (words (table s) (Crypto.X86_64.byteView s.mem) 0 (args s).n) (backward s) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 :=
  ⟨r.status, r.value, r.link, r.stack⟩

end Crypto.Kzg.CosetFft.X86_64

namespace Crypto.Kzg.CosetFft.RISCV64

example : Crypto.Baseline.Stateless.Equal (kzg_coset_fft.requirements) := kzg_coset_fft.equal

example (s : Crypto.RISCV64.CPU) : (frame s).bytes = 368 := rfl

example (s : Crypto.RISCV64.CPU) : stepBound s = (let k := degree s; 44 + (882 * 2^k + 63) + (25 + (2 + (9 + k*4 + 2^k * (12 + 7*k + 32))) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 661) + 16)) := by
  have f (k : Nat) : Crypto.Kzg.Fft.RISCV64.instructionBound k = 25 + (2 + (9 + k*4 + 2^k * (12 + 7*k + 32))) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 661) + 16 := by
    change 25 + (2 + (9 + k*4 + 2^k * (12 + 7*k + 32))) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * Crypto.Kzg.Fft.RISCV64.Joint.limit) + 16 = _
    rw [show Crypto.Kzg.Fft.RISCV64.Joint.limit = 661 by decide +kernel]
  unfold stepBound bound
  cases backward s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, f]
  all_goals
    unfold Crypto.Kzg.ShiftVals.RISCV64.stepBound
    rw [show Crypto.Kzg.ShiftVals.RISCV64.iterationLength = 882 by decide +kernel]
  all_goals first | rfl | exact Nat.add_right_comm _ _ _

example {base} (s out : Crypto.RISCV64.CPU) (r : Result base s out) :
    out.reg 10#5 = 0 ∧
    words (poly s) out.mem 0 (args s).n =
      reference (words (poly s) s.mem 0 (args s).n)
        (words (table s) s.mem 0 (args s).n) (backward s) ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  ⟨r.status, r.value, r.link, r.stack⟩

example {base} (c : Call base) (env : Environment base c.cpu) (es : List (List Crypto.RISCV64.Access))
    (out : Crypto.RISCV64.CPU) (h : specification.scheduled c env es out) :
    SailExecution c env es out := h

end Crypto.Kzg.CosetFft.RISCV64
