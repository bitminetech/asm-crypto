import Proofs.KzgComputeChallengeEqual
import Proofs.KzgComputeChallenge.ARMFPCR

set_option maxRecDepth 100000
set_option maxHeartbeats 500000

open Crypto.Kzg.ComputeChallenge
open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge blobToPolynomial bytesToKzgCommitment blsFieldToBytes)

example (size : Nat) (blob : Blob) (key : Bytes48) :
    reference size blob key = if size < 2097152 then ((1 : BitVec 64), none)
      else match blobToPolynomial blob with
           | .error _ => ((10 : BitVec 64), none)
           | .ok _ => match bytesToKzgCommitment key with
             | .error _ => ((13 : BitVec 64), none)
             | .ok c => ((0 : BitVec 64), some (blsFieldToBytes (computeChallenge blob c))) := by
  unfold reference required
  split
  · rfl
  · cases blobToPolynomial blob with
    | error => rfl
    | ok => cases bytesToKzgCommitment key <;> rfl

namespace Crypto.Kzg.ComputeChallenge.ARM64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_challenge.requirements) := kzg_compute_challenge.equal
example (i : HashImage) (base : Word) (s : Arm64.State) (size : Nat) :
    stepBound i base s size = 17924253 +
      Crypto.Kzg.Challenge.ARM64.Accelerated.budget
        (Crypto.Kzg.Challenge.ARM64.address i (hashBase base) .hash)
        (localStack s - 96#64) ((buffers s size).transcript.base + 8#64) (hashBase base + 180#64) := by
  have scalar : budget validateBound Crypto.Kzg.Challenge.ARM64.stepBound encodeBound = 17924253 := by decide +kernel
  have add (check hash encode extra : Nat) :
      budget check (hash + extra) encode = budget check hash encode + extra := by
    unfold budget
    omega
  rw [stepBound,hashBound,add,scalar]

example (s : Arm64.State) : (frame s).bytes = 2832 := rfl

example {rom base size i} (s out : Arm64.State) (c : Invocation rom base s size) (r : Result i c out) :
    reference size (inputBlob s) (commitment s) = (out.readReg64 .x0, if out.readReg64 .x0 = 0 then
      some (EthLib.Base.ByteOrder.toLE 32 (Crypto.P256.ModAdd.ARM64.readLimbs out.mem (buffers s size).output.base).value) else none) ∧
    (2097152 ≤ size → out.readReg64 .x0 ≠ 1) ∧
    (out.readReg64 .x0 ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.readReg64 .lr :=
  ⟨r.exactResult, r.sufficient, r.failure, r.returns⟩

end Crypto.Kzg.ComputeChallenge.ARM64

namespace Crypto.Kzg.ComputeChallenge.X86_64

example : Crypto.Baseline.Stateless.Equal kzg_compute_challenge.requirements := kzg_compute_challenge.equal
private theorem exactSteps (p : Profile) :
    stepBound p = (if p.adx then 18647570 else 22069700) := by
  have bytes : (ByteArray.mk (Array.replicate 131152 0)).size = 131152 := Array.size_replicate
  simp only [stepBound, budget, hashBound, Crypto.Kzg.Challenge.X86_64.stepBound,
    Crypto.Kzg.Challenge.X86_64.hardwareSteps, Crypto.X86_64.SHA.paddingCode, bytes]
  cases p <;> decide +kernel

example : stepBound .baseline = 22069700 := exactSteps .baseline
example : stepBound .sha = 18647570 := exactSteps .sha

example (s : X86.Cpu) : (frame s).bytes + 8 = 2640 := rfl

example {rom profile base size} (s out : X86.Cpu) (c : Invocation rom profile base s size) (r : Result c out) :
    reference size (inputBlob s) (commitment s) = (out.regs.get .rax, if out.regs.get .rax = 0 then
      some (EthLib.Base.ByteOrder.toLE 32 (Crypto.P256.ModAdd.X86_64.readLimbs out.mem (buffers s size).output.base).value) else none) ∧
    (2097152 ≤ size → out.regs.get .rax ≠ 1) ∧
    (out.regs.get .rax ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.read p = s.mem.read p) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

end Crypto.Kzg.ComputeChallenge.X86_64

namespace Crypto.Kzg.ComputeChallenge.RISCV64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_challenge.requirements) := kzg_compute_challenge.equal
example : stepBound = 35642574 := by decide +kernel

example (s : Crypto.RISCV64.CPU) : (frame s).bytes = 2992 := rfl

example {rom base size} (s out : Crypto.RISCV64.CPU) (c : Invocation rom base s size) (r : Result c out) :
    reference size (inputBlob s) (commitment s) = (out.reg 10#5, if out.reg 10#5 = 0 then
      some (EthLib.Base.ByteOrder.toLE 32 (Crypto.P256.ModAdd.RISCV64.readLimbs out.mem (buffers s size).output.base).value) else none) ∧
    (2097152 ≤ size → out.reg 10#5 ≠ 1) ∧
    (out.reg 10#5 ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

open Crypto.RISCV64.SailPort
example {base} (c : Call base) (env : Environment c.rom base c.cpu c.size) (events : Record)
    (out : Crypto.RISCV64.CPU) (h : specification.scheduled c env events out) :
    ∃ es f m n u, events = es ++ record f ∧ Journey c.variant c.ready env es m u ∧
      SailWrapper env.schedule es.length m u f n out ∧ StateAgrees n out ∧
      SystemRegistersAgree env.machine n := h

end Crypto.Kzg.ComputeChallenge.RISCV64
