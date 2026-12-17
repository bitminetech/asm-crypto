import Proofs.KzgComputeKzgProofEqual
import Proofs.KzgComputeKzgProof.ARMFPCR

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

open Crypto.Kzg.ComputeKzgProof
open EthLib.Cryptography.Kzg (Blob TrustedSetup computeKzgProof)

example (size : Nat) (st : TrustedSetup) (blob : Blob) (z : Vector UInt8 32) :
    reference size st blob z = if size < 2097152 then ((1 : BitVec 64), none)
      else match computeKzgProof st blob z with
           | .error _ => ((10 : BitVec 64), none)
           | .ok pair => ((0 : BitVec 64), some pair) := by
  unfold reference required
  split
  · rfl
  · cases computeKzgProof st blob z <;> rfl

namespace Crypto.Kzg.ComputeKzgProof.ARM64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_kzg_proof.requirements) := kzg_compute_kzg_proof.equal
example {base size rom} {s : Arm64.State} (c : Invocation rom base s size) :
    stepBound c = 34562458940 := by
  have h : openingLimit c = 34561094806 := by
    change (((28 + (21 + (25 + Crypto.Kzg.Domain.Qualified.ARM64.stepBound +
      (1 + (4096 * 64 + ((4096 * (Crypto.Kzg.Evaluate.ARM64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.ARM64.bodyBound 4096 + 16)) +
        6 + 4096 * Crypto.Kzg.Evaluate.ARM64.termCost) + 7 + (7 + Crypto.Kzg.Evaluate.ARM64.powerCost) + Crypto.Kzg.Evaluate.ARM64.finalCost)) + 16)))) + (21 + Crypto.Kzg.Domain.Qualified.ARM64.stepBound + 1)) +
      ((4096 * (Crypto.Kzg.ProofImpl.ARM64.factorCost + 5) + (6 + (Crypto.Kzg.BatchInverse.ARM64.bodyBound 4096 + 16)) + 1) +
        4096 * ((30 + ((21 + (25 + Crypto.Kzg.Domain.Qualified.ARM64.stepBound +
      (1 + (4096 * (Crypto.Kzg.QuotientInDomain.ARM64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.ARM64.bodyBound 4096 + 16)) +
        6 + 4096 * Crypto.Kzg.QuotientInDomain.ARM64.termCost) + 16)) + 1) + (6 + Crypto.Kzg.ProofImpl.ARM64.fieldCost .scale))) + 5))) +
      21 + Crypto.Kzg.G1Lincomb.ARM64.instructionBound 4096 + 16 = _
    decide +kernel
  rw [stepBound, h]
  decide +kernel

example (s : Arm64.State) : (frame s).bytes = 1712 := rfl

example {base size rom} (st : TrustedSetup) (s out : Arm64.State) (c : Invocation rom base s size) (r : Result c st out) :
    reference size st (source s) (inputZ s) = (out.readReg64 .x0, if out.readReg64 .x0 = 0 then
      some (⟨(Crypto.BlsFpNeg.ARM64.readWords out.mem (buffers s size).output.base).bytes⟩,
        Crypto.ChaCha20.readBytes out.mem (buffers s size).answer.base 32) else none) ∧
    (2097152 ≤ size → out.readReg64 .x0 ≠ 1) ∧
    (out.readReg64 .x0 ≠ 0 → ∀ p, ((buffers s size).output.Contains p ∨ (buffers s size).answer.Contains p) → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.readReg64 .lr :=
  ⟨r.exactResult, r.sufficient, r.failure, r.returns⟩

end Crypto.Kzg.ComputeKzgProof.ARM64

namespace Crypto.Kzg.ComputeKzgProof.X86_64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_kzg_proof.requirements .baseline) := kzg_compute_kzg_proof.equal .baseline
example {profile base size rom} {s : X86.Cpu} (c : Invocation rom profile base s size) :
    stepBound c = 61425477589 := by
  have h : openingLimit c = 61422875729 := by
    change (((28 + (21 + (25 + Crypto.Kzg.Domain.Qualified.X86_64.stepBound (openingContext c s).profile +
      (2 + (4096 * 64 + ((4096 * (Crypto.Kzg.Evaluate.X86_64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.X86_64.bodyBound 4096 + 16)) +
        11 + 4096 * Crypto.Kzg.Evaluate.X86_64.termCost) + 7 + (7 + Crypto.Kzg.Evaluate.X86_64.powerCost) + Crypto.Kzg.Evaluate.X86_64.finalCost)) + 16)))) + (21 + Crypto.Kzg.Domain.Qualified.X86_64.stepBound (openingContext c s).profile + 1)) +
      ((4096 * (Crypto.Kzg.ProofImpl.X86_64.factorCost + 5) + (6 + (Crypto.Kzg.BatchInverse.X86_64.bodyBound 4096 + 16)) + 1) +
        4096 * ((30 + ((21 + (25 + Crypto.Kzg.Domain.Qualified.X86_64.stepBound (openingContext c s).profile +
      (1 + (4096 * (Crypto.Kzg.QuotientInDomain.X86_64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.X86_64.bodyBound 4096 + 16)) +
        6 + 4096 * Crypto.Kzg.QuotientInDomain.X86_64.termCost) + 16)) + 1) + (6 + Crypto.Kzg.ProofImpl.X86_64.fieldCost .scale))) + 5))) +
      21 + Crypto.Kzg.G1Lincomb.X86_64.instructionBound 4096 + 16 = _
    cases (openingContext c s).profile <;> decide +kernel
  rw [stepBound, h]
  decide +kernel
example : Crypto.Baseline.Stateless.Equal (kzg_compute_kzg_proof.requirements .sha) := kzg_compute_kzg_proof.equal .sha

example (s : X86.Cpu) : (frame s).bytes + 8 = 1616 := rfl

example {profile base size rom} (st : TrustedSetup) (s out : X86.Cpu) (c : Invocation rom profile base s size) (r : Result c st out) :
    reference size st (source s) (inputZ s) = (out.regs.get .rax, if out.regs.get .rax = 0 then
      some (⟨(Crypto.BlsFpNeg.ARM64.readWords (Crypto.X86_64.byteView out.mem) (buffers s size).output.base).bytes⟩,
        Crypto.ChaCha20.readBytes (Crypto.X86_64.byteView out.mem) (buffers s size).answer.base 32) else none) ∧
    (2097152 ≤ size → out.regs.get .rax ≠ 1) ∧
    (out.regs.get .rax ≠ 0 → ∀ p, ((buffers s size).output.Contains p ∨ (buffers s size).answer.Contains p) → out.mem.read p = s.mem.read p) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

end Crypto.Kzg.ComputeKzgProof.X86_64

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_kzg_proof.requirements) := kzg_compute_kzg_proof.equal
example {base size rom} {s : Crypto.RISCV64.CPU} (c : Invocation rom base s size) :
    stepBound c = 74883606607 := by
  have h : openingLimit c = 74874711353 := by
    change (((28 + (21 + (25 + Crypto.Kzg.Domain.Qualified.RISCV64.stepBound +
      (1 + (4096 * 64 + ((4096 * (Crypto.Kzg.Evaluate.RISCV64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.RISCV64.bodyBound 4096 + 16)) +
        6 + 4096 * Crypto.Kzg.Evaluate.RISCV64.termCost) + 7 + (7 + Crypto.Kzg.Evaluate.RISCV64.powerCost) + Crypto.Kzg.Evaluate.RISCV64.finalCost)) + 16)))) + (21 + Crypto.Kzg.Domain.Qualified.RISCV64.stepBound + 1)) +
      ((4096 * (Crypto.Kzg.ProofImpl.RISCV64.factorCost + 5) + (10 + (Crypto.Kzg.BatchInverse.RISCV64.bodyBound 4096 + 16)) + 1) +
        4096 * ((30 + ((21 + (25 + Crypto.Kzg.Domain.Qualified.RISCV64.stepBound +
      (1 + (4096 * (Crypto.Kzg.QuotientInDomain.RISCV64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.RISCV64.bodyBound 4096 + 16)) +
        6 + 4096 * Crypto.Kzg.QuotientInDomain.RISCV64.termCost) + 16)) + 1) + (10 + Crypto.Kzg.ProofImpl.RISCV64.fieldCost .scale))) + 5))) +
      21 + Crypto.Kzg.G1Lincomb.RISCV64.instructionBound 4096 + 16 = _
    decide +kernel
  rw [stepBound, h]
  decide +kernel

example (s : Crypto.RISCV64.CPU) : (frame s).bytes = 1840 := rfl

example {base size rom} (st : TrustedSetup) (s out : Crypto.RISCV64.CPU) (c : Invocation rom base s size) (r : Result c st out) :
    reference size st (source s) (inputZ s) = (out.reg 10#5, if out.reg 10#5 = 0 then
      some (⟨(Crypto.BlsFpNeg.ARM64.readWords out.mem (buffers s size).output.base).bytes⟩,
        Crypto.ChaCha20.readBytes out.mem (buffers s size).answer.base 32) else none) ∧
    (2097152 ≤ size → out.reg 10#5 ≠ 1) ∧
    (out.reg 10#5 ≠ 0 → ∀ p, ((buffers s size).output.Contains p ∨ (buffers s size).answer.Contains p) → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

open Crypto.RISCV64.SailPort
example {base} (c : Call base) (env : Environment c.rom base c.cpu c.size) (events : Trace)
    (out : Crypto.RISCV64.CPU) (h : specification.scheduled c env events out) :
    ∃ es f m n u, events = es ++ f ∧ History c.ready env es m u ∧
      SailWrapper env.schedule es.length m u f n out ∧ StateAgrees n out ∧
      SystemRegistersAgree env.machine n := h

end Crypto.Kzg.ComputeKzgProof.RISCV64
