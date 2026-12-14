import Proofs.KzgCellChallenge

open Crypto.Baseline
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof computeVerifyCellKzgProofBatchChallenge)

namespace Crypto.Kzg.CellChallenge

private def expected (args : Inputs) :=
  let r := computeVerifyCellKzgProofBatchChallenge (args.commitments.map KZGCommitment.mk)
    (args.entries.map fun e => e.commitmentIndex.toNat) (args.entries.map fun e => e.cellIndex.toNat)
    (args.entries.map fun e => e.evaluations.toArray) (args.entries.map fun e => KZGProof.mk e.proof)
  toLE 32 (r.val * 2 ^ 256 % Crypto.Kzg.FrSub.modulus)

example (m n : Nat) : scratchBytes m n = 112 + 48 * m + 2112 * n := scratch_size m n

namespace ARM64
open Qualified
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)

example : Stateless.Equal Qualified.specification.requirements := kzg_cell_challenge.equal

private def expectedSHA (i : Image) (base : Word) : Arm64.Program :=
  let target := shaBase i (base + 64#64)
  match i with
  | .linuxShaRunner | .linuxShaProbe | .macosShaProbe | .windowsShaRunner | .windowsShaProbe =>
    Crypto.ARM64.SHA.program target
  | .linuxRunner | .linuxProbe | .macosProbe | .windowsRunner | .windowsProbe =>
    Crypto.ARM64.Imported.program target

example {i base} (a : Enough i base) : (expectedSHA i base).CodeLoaded a.cpu.mem := by
  have eq : expectedSHA i base = programs i base .sha := by cases i <;> rfl
  rw [eq]
  exact a.load .sha

example {i base} (a : Enough i base) (fpcr : BitVec 32) (out : Crypto.ARM64.CallFrame.State)
    (h : (Call.mk i fpcr (.inl a)).Result out) :
    out.fpcr = fpcr ∧ out.cpu.readReg64 .x0 = 0#64 ∧
    scratchBytes a.args.commitments.size a.args.entries.size ≤ a.extent ∧
    Crypto.ARM64.SHA.PreservedVectors a.cpu out.cpu ∧
    encode (readLimbs out.cpu.mem (a.cpu.readReg64 .x2)) = expected a.args :=
  ⟨h.1, h.2.status, h.2.sufficient, h.2.abi.vectors, h.2.value⟩

example {i base} (b : Short i base) (fpcr : BitVec 32) (out : Crypto.ARM64.CallFrame.State)
    (h : (Call.mk i fpcr (.inr b)).Result out) :
    out.fpcr = fpcr ∧ out.cpu.readReg64 .x0 = 1#64 ∧
    b.extent < scratchBytes b.args.commitments.size b.args.entries.size ∧
    ∀ p, (shortScope b.toEntry).shared p → out.cpu.mem.cells p = b.cpu.mem.cells p :=
  ⟨h.1, h.2.status, h.2.insufficient, h.2.unchanged⟩
end ARM64

namespace X86_64
open Guard
open Crypto.P256.ModAdd.X86_64 (readLimbs)

example : Stateless.Equal Guard.specification.requirements := kzg_cell_challenge.equal

private def expectedSHA : Image → Array UInt8
  | .linuxShaRunner | .linuxShaProbe | .macosShaProbe | .windowsShaRunner | .windowsShaProbe =>
    Crypto.X86_64.SHA.image
  | .linuxRunner | .linuxProbe | .macosProbe | .windowsRunner | .windowsProbe => Crypto.X86_64.image

example {i base} (a : Enough i base) :
    ∀ j, j < (expectedSHA i).size → a.cpu.mem.read (shaBase i (base + 64#64) + BitVec.ofNat 64 j) =
      (expectedSHA i)[j]!.toBitVec := by
  have eq : expectedSHA i = hashBytes i := by cases i <;> rfl
  rw [eq]
  exact a.hashLoaded

example {i base} (a : Enough i base) (out : X86.Cpu) (h : (Call.mk i (.inl a)).Result out) :
    out.regs.get .rax = 0#64 ∧ scratchBytes a.args.commitments.size a.args.entries.size ≤ a.extent ∧
    profilePlatform i out = profilePlatform i a.cpu ∧
    toLE 32 (readLimbs out.mem (a.cpu.regs.get .rdx)).value = expected a.args :=
  ⟨h.success, h.sufficient, h.platform, h.value⟩

example {base} (i : Image) (b : Short base) (out : X86.Cpu) (h : (Call.mk i (.inr b)).Result out) :
    out.regs.get .rax = 1#64 ∧ b.extent < scratchBytes b.args.commitments.size b.args.entries.size ∧
    ∀ p, (shortScope b.toEntry).protected p → out.mem.read p = b.cpu.mem.read p :=
  ⟨h.status, h.insufficient, h.unchanged⟩
end X86_64

namespace RISCV64
open Qualified
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine)

example : Stateless.Equal Qualified.specification.requirements := kzg_cell_challenge.equal

example {i base} (a : Enough i base) (out : CPU × Machine) (h : (Call.mk i (.inl a)).Result out) :
    out.1.reg 10#5 = 0#64 ∧ scratchBytes a.args.commitments.size a.args.entries.size ≤ a.extent ∧
    encode (readLimbs out.1.mem (a.cpu.reg 12#5)) = expected a.args :=
  ⟨h.success, h.sufficient, h.value⟩

example {base} (i : Image) (b : Short base) (out : CPU × Machine) (h : (Call.mk i (.inr b)).Result out) :
    out.1.reg 10#5 = 1#64 ∧ b.extent < scratchBytes b.args.commitments.size b.args.entries.size ∧
    ∀ p, (shortScope b.toEntry).protected p → out.1.mem.cells p = b.cpu.mem.cells p :=
  ⟨h.status, h.insufficient, h.unchanged⟩

example {base} (c : Call base) (env : c.Environment) (events out) (h : c.Run env events out) :
    ∃ head m s, ScalarRun (c.schedule env) 0 (c.machine env) c.entry.cpu head m s ∧
      c.Rest env m s head events out := h
end RISCV64

end Crypto.Kzg.CellChallenge
