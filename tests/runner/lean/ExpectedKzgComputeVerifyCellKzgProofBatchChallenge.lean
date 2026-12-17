import Proofs.KzgComputeVerifyCellKzgProofBatchChallengeEqual
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMFPCR

set_option maxRecDepth 100000
set_option maxHeartbeats 2600000
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof validateKzgG1 cellToCosetEvals
  blsFieldToBytes computeVerifyCellKzgProofBatchChallenge)
open EthLib.Cryptography.Kzg.Constants (CELLS_PER_EXT_BLOB)

example (capacity : Nat) (q : Request) :
    reference capacity q =
      if capacity < 2097152 + 8192 * (q.commitments.size + q.commitmentIndices.size) then
        ((1 : BitVec 64), none)
      else if ¬ (q.cellIndices.size = q.n ∧ q.cells.size = q.n ∧ q.proofs.size = q.n) then (15,none)
      else if ¬ q.commitments.all validateKzgG1 then (13,none)
      else if q.commitmentIndices.any (fun i => decide (q.m ≤ i.toNat)) then (17,none)
      else if q.cellIndices.any (fun i => decide (CELLS_PER_EXT_BLOB ≤ i.toNat)) then (16,none)
      else if ¬ q.proofs.all validateKzgG1 then (14,none)
      else match q.cells.mapM cellToCosetEvals with
        | .error _ => (10,none)
        | .ok values =>
          (0, some (blsFieldToBytes (computeVerifyCellKzgProofBatchChallenge
            (q.commitments.map KZGCommitment.mk) (q.commitmentIndices.map UInt64.toNat)
            (q.cellIndices.map UInt64.toNat) values (q.proofs.map KZGProof.mk)))) := rfl

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

example : Crypto.Baseline.Stateless.Equal kzg_compute_verify_cell_kzg_proof_batch_challenge.requirements := kzg_compute_verify_cell_kzg_proof_batch_challenge.equal
example (s : Arm64.State) : (stack s).bytes = 2832 := rfl

example {base} (c : Call base) : bound c = 192 + (validationBudget c.config.request +
    successBudget c.config.variant base (c.invocation.cpu.sp - 96#64)
      c.config.buffers c.config.request) := rfl

example {b : Buffers} {q : Request} {rom} {image} (s out : Arm64.State)
    (r : Outcome image s out b q rom) :
    reference b.scratch.bytes q = (out.readReg64 .x0, if out.readReg64 .x0 = 0 then
      some (EthLib.Base.ByteOrder.toLE 32
        (Crypto.P256.ModAdd.ARM64.readLimbs out.mem b.challenge).value) else none) ∧
    (required q ≤ b.scratch.bytes → out.readReg64 .x0 ≠ 1) ∧
    (out.readReg64 .x0 ≠ 0 → Same s.mem out.mem b.output) ∧
    ((b.scratch.bytes < required q ∨ ¬ Lengths q) → Same s.mem out.mem b.scratch) ∧
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp :=
  ⟨r.result.exactResult,r.result.sufficient,r.result.unchanged,r.scratch,
    r.result.returned,r.result.stackRestored⟩

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

example : Crypto.Baseline.Stateless.Equal kzg_compute_verify_cell_kzg_proof_batch_challenge.requirements := kzg_compute_verify_cell_kzg_proof_batch_challenge.equal
example (s : Crypto.RISCV64.CPU) : (stack s).bytes = 2992 := rfl

example {base} (c : Call base) : bound c = 192 + (validationBudget c.config.request +
    successBudget c.config.variant base (c.invocation.cpu.reg 2#5 - 112#64)
      c.config.buffers c.config.request) := rfl

example {b : Buffers} {q : Request} {rom} (s out : Crypto.RISCV64.CPU)
    (r : Outcome s out b q rom) :
    reference b.scratch.bytes q = (out.reg 10#5, if out.reg 10#5 = 0 then
      some (EthLib.Base.ByteOrder.toLE 32
        (Crypto.P256.ModAdd.RISCV64.readLimbs out.mem b.challenge).value) else none) ∧
    (required q ≤ b.scratch.bytes → out.reg 10#5 ≠ 1) ∧
    (out.reg 10#5 ≠ 0 → Same s.mem out.mem b.output) ∧
    ((b.scratch.bytes < required q ∨ ¬ Lengths q) → Same s.mem out.mem b.scratch) ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  ⟨r.result.exactResult,r.result.sufficient,r.result.unchanged,r.scratch,
    r.result.returned,r.result.stackRestored⟩

open Crypto.RISCV64.SailPort
example {base} (c : Call base) (e : Ambient c.invocation) (f : Iteration.Record)
    (out : Crypto.RISCV64.CPU) (h : specification.scheduled c e f out) :
    ∃ (before : Iteration.Record) (trace : Trace) (z : Point) (m : Machine), f = before ++ Iteration.record trace ∧
      SailWrapper e.memory before.length z.machine z.cpu trace m out ∧
      StateAgrees m out ∧ SystemRegistersAgree z.machine m := by
  change Scheduled c e f out at h
  obtain ⟨before,z,site,m,trace,_,_,run,agree,system⟩ := h
  exact ⟨before,_,z,m,trace,run,agree,system⟩

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
open Crypto.X86_64 (byteView)

example : Crypto.Baseline.Stateless.Equal kzg_compute_verify_cell_kzg_proof_batch_challenge.requirements := kzg_compute_verify_cell_kzg_proof_batch_challenge.equal
example (s : X86.Cpu) : (stack s).bytes + 8 = 2656 := rfl

example {base} (c : Call base) : bound c = 192 + (validationBudget c.config.request c.config.variant.accelerated +
    successBudget c.config.variant base (c.invocation.cpu.regs.get .rsp - 72#64)
      c.config.buffers c.config.request) := rfl

example {b : Buffers} {q : Request} {rom} {image} (s out : X86.Cpu)
    (r : Outcome image s out b q rom) :
    reference b.scratch.bytes q = (out.regs.get .rax, if out.regs.get .rax = 0 then
      some (EthLib.Base.ByteOrder.toLE 32
        (Crypto.P256.ModAdd.X86_64.readLimbs out.mem b.challenge).value) else none) ∧
    (required q ≤ b.scratch.bytes → out.regs.get .rax ≠ 1) ∧
    (out.regs.get .rax ≠ 0 → Same (byteView s.mem) (byteView out.mem) b.output) ∧
    ((b.scratch.bytes < required q ∨ ¬ Lengths q) → Same (byteView s.mem) (byteView out.mem) b.scratch) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 :=
  ⟨r.result.exactResult,r.result.sufficient,r.result.unchanged,r.scratch,
    r.result.returned,r.result.stackRestored⟩

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
