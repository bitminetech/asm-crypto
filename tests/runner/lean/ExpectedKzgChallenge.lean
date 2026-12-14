import Proofs.KzgChallenge

open Crypto.Baseline
open EthLib.Base.ByteOrder (toLE)

namespace Crypto.Kzg.Challenge

namespace ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)

example : Stateless.Equal specification.requirements := kzg_challenge.equal

private def expectedSHA (i : Image) (base : Word) : Arm64.Program :=
  let target := address i base .hash
  match i with
  | .linuxSha | .linuxShaProbe | .macosSha | .windowsSha | .windowsShaProbe => Crypto.ARM64.SHA.program target
  | .linux | .linuxProbe | .macos | .windows | .windowsProbe => Crypto.ARM64.Imported.program target

example {i base} (a : Full i base) : (expectedSHA i base).CodeLoaded a.cpu.mem := by
  have eq : expectedSHA i base = text i base .hash := by cases i <;> rfl
  rw [eq]
  exact a.load .hash

example {i base} (a : Full i base) (fpcr : BitVec 32) (out : Crypto.ARM64.CallFrame.State)
    (h : (Call.mk i fpcr (.inl a)).Result out) :
    Crypto.ARM64.SHA.PreservedVectors a.cpu out.cpu := h.2.1.abi.vectors

example {image base} (a : Full image base) (fpcr : BitVec 32) (out : Crypto.ARM64.CallFrame.State)
    (h : (Call.mk image fpcr (.inl a)).Result out) :
    out.fpcr = fpcr ∧ out.cpu.readReg64 .x0 = 0#64 ∧
    encode (readLimbs out.cpu.mem (a.cpu.readReg64 .x3)) =
      toLE 32 ((EthLib.Cryptography.Kzg.computeChallenge a.blob ⟨a.commitment⟩).val *
        2 ^ 256 % Crypto.Kzg.FrSub.modulus) :=
  ⟨h.1, h.2.1.success, h.2.2⟩

example {image base} (b : Short image base) (fpcr : BitVec 32) (out : Crypto.ARM64.CallFrame.State)
    (h : (Call.mk image fpcr (.inr b)).Result out) :
    out.fpcr = fpcr ∧ out.cpu.readReg64 .x0 = 1#64 ∧
    ∀ p, (resultRegion b.cpu).Contains p → out.cpu.mem.cells p = b.cpu.mem.cells p :=
  ⟨h.1, h.2.status, h.2.unchanged _ (by simp [shortShared])⟩

end ARM64

namespace X86_64
open Crypto.P256.ModAdd.X86_64 (readLimbs)

example : Stateless.Equal specification.requirements := kzg_challenge.equal

-- Require the actual scalar/SHA-NI image at each call target. A matching
-- instruction displacement alone does not establish callee coverage.
private def expectedSHA : Image → Array UInt8
  | .linuxProbe | .linuxRunner | .windowsProbe | .windowsRunner | .macosProbe =>
    Crypto.X86_64.image
  | .linuxShaProbe | .linuxShaRunner | .windowsShaProbe | .windowsShaRunner | .macosShaProbe =>
    Crypto.X86_64.SHA.image

example (i : Image) : hashBytes i = expectedSHA i := by cases i <;> rfl

example {i base} (a : FullInvocation i base) :
    ∀ j, j < (expectedSHA i).size → a.cpu.mem.read (callTarget i base true + BitVec.ofNat 64 j) =
      (expectedSHA i)[j]!.toBitVec := by
  have eq : expectedSHA i = hashBytes i := by cases i <;> rfl
  rw [eq]
  exact a.hashLoaded

example {i base} (a : FullInvocation i base) (out : X86.Cpu)
    (h : (Call.mk i (.inl a)).Result out) :
    Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform a.cpu :=
  congrArg Prod.fst h.1.platform

example {image base} (a : FullInvocation image base) (out : X86.Cpu)
    (h : (Call.mk image (.inl a)).Result out) :
    out.regs.get .rax = 0#64 ∧
    toLE 32 (readLimbs out.mem (a.cpu.regs.get .rcx)).value =
      toLE 32 ((EthLib.Cryptography.Kzg.computeChallenge a.blob ⟨a.commitment⟩).val *
        2 ^ 256 % Crypto.Kzg.FrSub.modulus) :=
  ⟨h.1.success, h.2⟩

example {image base} (b : Short image base) (out : X86.Cpu)
    (h : (Call.mk image (.inr b)).Result out) :
    out.regs.get .rax = 1#64 ∧
    ∀ p, (resultRegion b.cpu).Contains p → out.mem.read p = b.cpu.mem.read p :=
  ⟨h.status, h.unchanged _ (by simp [shortShared])⟩

end X86_64

namespace RISCV64
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine)

example : Stateless.Equal specification.requirements := kzg_challenge.equal

example {image base} (a : FullInvocation image base) (out : CPU × Machine)
    (h : (Call.mk image (.inl a)).Result out) :
    out.1.reg 10#5 = 0#64 ∧
    encode (readLimbs out.1.mem (a.cpu.reg 13#5)) =
      toLE 32 ((EthLib.Cryptography.Kzg.computeChallenge a.blob ⟨a.commitment⟩).val *
        2 ^ 256 % Crypto.Kzg.FrSub.modulus) :=
  ⟨h.1.success, h.2⟩

example {image base} (b : Short image base) (out : CPU × Machine)
    (h : (Call.mk image (.inr b)).Result out) :
    out.1.reg 10#5 = 1#64 ∧
    ∀ p, (resultRegion b.cpu).Contains p → out.1.mem.cells p = b.cpu.mem.cells p :=
  ⟨h.status, h.unchanged _ (by simp [shortShared])⟩

example {base} (c : Call base) (env : c.Environment) (events out) (h : c.Run env events out) :
    ∃ head m s, ScalarRun (c.schedule env) 0 (c.machine env) c.cpu head m s ∧
      c.Rest env m s head events out := h

end RISCV64
end Crypto.Kzg.Challenge
