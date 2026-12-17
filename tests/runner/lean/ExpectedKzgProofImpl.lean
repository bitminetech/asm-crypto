import Proofs.KzgProofImplEqual
import Proofs.KzgProofImpl.ARMFPCR

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

open Crypto.Kzg.ProofImpl
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.G1Fft (HasPoint)
open EthLib.Cryptography.Kzg (TrustedSetup Polynomial computeKzgProofImpl compressG1)
open EthLib.Cryptography.Bls (Fr)

example (st : TrustedSetup) (poly : Polynomial) (z : Fr) :
    reference st poly z = computeKzgProofImpl st poly z := rfl

namespace Crypto.Kzg.ProofImpl.ARM64

example : Crypto.Baseline.Stateless.Equal kzg_proof_impl.requirements := kzg_proof_impl.equal

example {base} (c : Call base) : (layoutAt c.cpu).area.bytes = 1616 := rfl

example {base} (c : Call base) : specification.stepBound c = 34561094806 := by
  change (((28 + (21 + (25 + Crypto.Kzg.Domain.Qualified.ARM64.stepBound +
    (1 + (4096 * 64 + ((4096 * (Crypto.Kzg.Evaluate.ARM64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.ARM64.bodyBound 4096 + 16)) +
      6 + 4096 * Crypto.Kzg.Evaluate.ARM64.termCost) + 7 + (7 + Crypto.Kzg.Evaluate.ARM64.powerCost) + Crypto.Kzg.Evaluate.ARM64.finalCost)) + 16)))) + (21 + Crypto.Kzg.Domain.Qualified.ARM64.stepBound + 1)) +
    ((4096 * (factorCost + 5) + (6 + (Crypto.Kzg.BatchInverse.ARM64.bodyBound 4096 + 16)) + 1) +
      4096 * ((30 + ((21 + (25 + Crypto.Kzg.Domain.Qualified.ARM64.stepBound +
    (1 + (4096 * (Crypto.Kzg.QuotientInDomain.ARM64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.ARM64.bodyBound 4096 + 16)) +
      6 + 4096 * Crypto.Kzg.QuotientInDomain.ARM64.termCost) + 16)) + 1) + (6 + fieldCost .scale))) + 5))) +
    21 + Crypto.Kzg.G1Lincomb.ARM64.instructionBound 4096 + 16 = _
  decide +kernel

open Crypto.ARM64.Imported (InstructionObservation)
example {base} (c : Call base) (env : c.Environment) (es : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu es out := run

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    (∃ p y, HasPoint out.mem (request c.cpu).out p ∧ residue out.mem (request c.cpu).y = encodeValue y ∧
      reference c.setup ((request c.cpu).eval.polynomial c.cpu.mem).toArray ((request c.cpu).eval.atZ c.cpu.mem) =
        .ok (⟨compressG1 p⟩,y)) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp := by
  refine ⟨?_, h.pc, h.stackRestored⟩
  obtain ⟨p, stored, _, eq⟩ := h.output.output
  exact ⟨p, _, stored, h.output.value, eq⟩

end Crypto.Kzg.ProofImpl.ARM64

namespace Crypto.Kzg.ProofImpl.X86_64

example : Crypto.Baseline.Stateless.Equal kzg_proof_impl.requirements := kzg_proof_impl.equal

example {base} (c : Caller base) : (layoutAt c.ctx.entry).area.bytes = 1544 := rfl

example {base} (c : Caller base) : specification.stepBound c = 61422875729 := by
  change (((28 + (21 + (25 + Crypto.Kzg.Domain.Qualified.X86_64.stepBound c.ctx.profile +
    (2 + (4096 * 64 + ((4096 * (Crypto.Kzg.Evaluate.X86_64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.X86_64.bodyBound 4096 + 16)) +
      11 + 4096 * Crypto.Kzg.Evaluate.X86_64.termCost) + 7 + (7 + Crypto.Kzg.Evaluate.X86_64.powerCost) + Crypto.Kzg.Evaluate.X86_64.finalCost)) + 16)))) + (21 + Crypto.Kzg.Domain.Qualified.X86_64.stepBound c.ctx.profile + 1)) +
    ((4096 * (factorCost + 5) + (6 + (Crypto.Kzg.BatchInverse.X86_64.bodyBound 4096 + 16)) + 1) +
      4096 * ((30 + ((21 + (25 + Crypto.Kzg.Domain.Qualified.X86_64.stepBound c.ctx.profile +
    (1 + (4096 * (Crypto.Kzg.QuotientInDomain.X86_64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.X86_64.bodyBound 4096 + 16)) +
      6 + 4096 * Crypto.Kzg.QuotientInDomain.X86_64.termCost) + 16)) + 1) + (6 + fieldCost .scale))) + 5))) +
    21 + Crypto.Kzg.G1Lincomb.X86_64.instructionBound 4096 + 16 = _
  cases c.ctx.profile <;> decide +kernel

open X86 Crypto.X86_64
example {base} (c : Caller base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) : History (c.platform.session env) es out := run

example {base} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    (∃ p y, HasPoint (view out) c.ctx.req.out p ∧ residue (view out) c.ctx.req.y = encodeValue y ∧
      reference c.setup (c.ctx.req.eval.polynomial (view c.ctx.entry)).toArray (c.ctx.req.eval.atZ (view c.ctx.entry)) =
        .ok (⟨compressG1 p⟩,y)) ∧
    out.rip = c.ctx.entry.mem.readSize .q (c.ctx.entry.regs.get .rsp) ∧
    out.regs.get .rsp = c.ctx.entry.regs.get .rsp + 8#64 ∧
    Crypto.Kzg.FrPow.X86_64.abiPlatform out = Crypto.Kzg.FrPow.X86_64.abiPlatform c.ctx.entry := by
  refine ⟨?_, h.pc, h.stack, h.platform⟩
  obtain ⟨p, stored, _, eq⟩ := h.output.output
  exact ⟨p, _, stored, h.output.value, eq⟩

end Crypto.Kzg.ProofImpl.X86_64

namespace Crypto.Kzg.ProofImpl.RISCV64

example : Crypto.Baseline.Stateless.Equal kzg_proof_impl.requirements := kzg_proof_impl.equal

example {base} (c : Caller base) : (layoutAt c.platform.cpu).area.bytes = 1728 := rfl

example {base} (c : Caller base) : specification.stepBound c = 74874711353 := by
  change (((28 + (21 + (25 + Crypto.Kzg.Domain.Qualified.RISCV64.stepBound +
    (1 + (4096 * 64 + ((4096 * (Crypto.Kzg.Evaluate.RISCV64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.RISCV64.bodyBound 4096 + 16)) +
      6 + 4096 * Crypto.Kzg.Evaluate.RISCV64.termCost) + 7 + (7 + Crypto.Kzg.Evaluate.RISCV64.powerCost) + Crypto.Kzg.Evaluate.RISCV64.finalCost)) + 16)))) + (21 + Crypto.Kzg.Domain.Qualified.RISCV64.stepBound + 1)) +
    ((4096 * (factorCost + 5) + (10 + (Crypto.Kzg.BatchInverse.RISCV64.bodyBound 4096 + 16)) + 1) +
      4096 * ((30 + ((21 + (25 + Crypto.Kzg.Domain.Qualified.RISCV64.stepBound +
    (1 + (4096 * (Crypto.Kzg.QuotientInDomain.RISCV64.factorCost + 5) + (7 + (Crypto.Kzg.BatchInverse.RISCV64.bodyBound 4096 + 16)) +
      6 + 4096 * Crypto.Kzg.QuotientInDomain.RISCV64.termCost) + 16)) + 1) + (10 + fieldCost .scale))) + 5))) +
    21 + Crypto.Kzg.G1Lincomb.RISCV64.instructionBound 4096 + 16 = _
  decide +kernel

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
example {base} (c : Caller base) (env : c.Environment) (es : Events) (out : CPU)
    (run : specification.scheduled c env es out) :
    ∃ n, (∃ body tail m u, es = body ++ tail ∧ History (c.platform.session env) body m u ∧
        SailRun c.ctx.base env.schedule body.length m u tail n out ∧
        Crypto.BlsClearCofactor.RISCV64.Retirement env.schedule body.length m u tail n out) ∧ StateAgrees n out ∧
      SystemRegistersAgree c.platform.machine n := run

example {base} (c : Caller base) (out : CPU) (h : specification.result c out) :
    (∃ p y, HasPoint out.mem (request c.platform.cpu).out p ∧ residue out.mem (request c.platform.cpu).y = encodeValue y ∧
      reference c.setup ((request c.platform.cpu).eval.polynomial c.platform.cpu.mem).toArray ((request c.platform.cpu).eval.atZ c.platform.cpu.mem) =
        .ok (⟨compressG1 p⟩,y)) ∧
    out.pc = c.platform.cpu.reg 1#5 ∧ out.reg 2#5 = c.platform.cpu.reg 2#5 ∧
    out.reg 3#5 = c.platform.cpu.reg 3#5 ∧ out.reg 4#5 = c.platform.cpu.reg 4#5 := by
  refine ⟨?_, h.pc, h.stack, h.gp, h.tp⟩
  obtain ⟨p, stored, _, eq⟩ := h.output.output
  exact ⟨p, _, stored, h.output.value, eq⟩

end Crypto.Kzg.ProofImpl.RISCV64
