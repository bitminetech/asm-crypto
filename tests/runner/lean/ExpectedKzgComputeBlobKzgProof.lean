import Proofs.KzgComputeBlobKzgProofEqual
import Proofs.KzgComputeBlobKzgProof.ARMFPCR

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

open Crypto.Kzg.ComputeBlobKzgProof
open EthLib.Cryptography.Kzg (Blob TrustedSetup computeBlobKzgProof)

example (size : Nat) (st : TrustedSetup) (blob : Blob) (z : Vector UInt8 48) :
    reference size st blob z = if size < 2097152 then ((1 : BitVec 64), none)
      else match computeBlobKzgProof st blob z with
           | .error (.invalidCommitment _) => ((13 : BitVec 64), none)
           | .error _ => ((10 : BitVec 64), none)
           | .ok pair => ((0 : BitVec 64), some pair) := by
  unfold reference required
  split
  · rfl
  · cases computeBlobKzgProof st blob z with
    | ok => rfl
    | error e => cases e <;> rfl

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_blob_kzg_proof.requirements) := kzg_compute_blob_kzg_proof.equal
example {base size rom} (i : HashImage) {s : Arm64.State} (c : Invocation rom base s size) :
    stepBound i c = 34579251768 +
      Crypto.Kzg.Challenge.ARM64.Accelerated.budget
        (Crypto.Kzg.Challenge.ARM64.address i (hashBase base) .hash)
        (localStack s - 96#64) ((buffers s size).transcript.base + 8#64) (hashBase base + 180#64) := by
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
  have scalar : budget validateBound Crypto.Kzg.Challenge.ARM64.stepBound 34561094806 finalBound = 34579251768 := by decide +kernel
  have add (check hash core compression extra : Nat) :
      budget check (hash + extra) core compression = budget check hash core compression + extra := by
    unfold budget
    omega
  rw [stepBound, h,hashBound,add,scalar]

example (s : Arm64.State) : (frame s).bytes = 2832 := rfl

example {base size rom} (i : HashImage) (st : TrustedSetup) (s out : Arm64.State) (c : Invocation rom base s size) (r : Result i c st out) :
    reference size st (source s) (commitmentBytes s) = (out.readReg64 .x0, if out.readReg64 .x0 = 0 then
      some ⟨(Crypto.BlsFpNeg.ARM64.readWords out.mem (buffers s size).output.base).bytes⟩ else none) ∧
    (2097152 ≤ size → out.readReg64 .x0 ≠ 1) ∧
    (out.readReg64 .x0 ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.readReg64 .lr :=
  ⟨r.exactResult, r.sufficient, r.failure, r.returns⟩

end Crypto.Kzg.ComputeBlobKzgProof.ARM64

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_blob_kzg_proof.requirements) := kzg_compute_blob_kzg_proof.equal
example {profile base size rom} (i : HashImage) {s : X86.Cpu} (c : Invocation rom profile base s size) :
    stepBound i c = (if profile.adx then 61442026867 else 61445448997) := by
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
  have bytes : (ByteArray.mk (Array.replicate 131152 0)).size = 131152 := Array.size_replicate
  simp only [budget, hashBound, Crypto.Kzg.Challenge.X86_64.stepBound,
    Crypto.Kzg.Challenge.X86_64.hardwareSteps, Crypto.X86_64.SHA.paddingCode, bytes]
  cases profile <;> decide +kernel

example (s : X86.Cpu) : (frame s).bytes + 8 = 2640 := rfl

example {profile base size rom} (st : TrustedSetup) (s out : X86.Cpu) (c : Invocation rom profile base s size) (r : Result c st out) :
    reference size st (source s) (commitmentBytes s) = (out.regs.get .rax, if out.regs.get .rax = 0 then
      some ⟨(Crypto.BlsFpNeg.ARM64.readWords (Crypto.X86_64.byteView out.mem) (buffers s size).output.base).bytes⟩ else none) ∧
    (2097152 ≤ size → out.regs.get .rax ≠ 1) ∧
    (out.regs.get .rax ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.read p = s.mem.read p) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

end Crypto.Kzg.ComputeBlobKzgProof.X86_64

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

example : Crypto.Baseline.Stateless.Equal (kzg_compute_blob_kzg_proof.requirements) := kzg_compute_blob_kzg_proof.equal
example {base size rom} (i : HashImage) {s : Crypto.RISCV64.CPU} (c : Invocation rom base s size) :
    stepBound i c = 74910858787 := by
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

example (s : Crypto.RISCV64.CPU) : (frame s).bytes = 2992 := rfl

example {base size rom} (st : TrustedSetup) (s out : Crypto.RISCV64.CPU) (c : Invocation rom base s size) (r : Result c st out) :
    reference size st (source s) (commitmentBytes s) = (out.reg 10#5, if out.reg 10#5 = 0 then
      some ⟨(Crypto.BlsFpNeg.ARM64.readWords out.mem (buffers s size).output.base).bytes⟩ else none) ∧
    (2097152 ≤ size → out.reg 10#5 ≠ 1) ∧
    (out.reg 10#5 ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

open Crypto.RISCV64.SailPort
example {base} (c : Call base) (env : Environment c.rom base c.cpu c.size) (events : Record)
    (out : Crypto.RISCV64.CPU) (h : specification.scheduled c env events out) :
    ∃ es f m n u, events = es ++ record f ∧ History c.variant c.ready env es m u ∧
      SailWrapper env.schedule es.length m u f n out ∧ StateAgrees n out ∧
      SystemRegistersAgree env.machine n := h

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
