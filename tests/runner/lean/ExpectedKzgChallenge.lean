import Proofs.KzgChallenge

open Crypto.Baseline
open EthLib.Base.ByteOrder (toLE)

namespace Crypto.Kzg.Challenge

namespace ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)

example : Stateless.Equal specification.requirements := kzg_challenge.equal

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
