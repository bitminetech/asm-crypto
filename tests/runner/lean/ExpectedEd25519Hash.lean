import Proofs.Ed25519Hash.AllEqual

open Crypto.Baseline Crypto.Ed25519.Hash

example (profile : ARM64.LinkProfile) :
    Stateless.Equal (ARM64.ed25519_hash.requirements profile) :=
  ARM64.ed25519_hash.equal profile

example (profile : X86_64.LinkProfile) :
    Stateless.Equal (X86_64.ed25519_hash.requirements profile) :=
  X86_64.ed25519_hash.equal profile

example : Stateless.Equal RISCV64.ed25519_hash.requirements :=
  RISCV64.ed25519_hash.equal

-- Audit the platform clauses through the specification consumed by the equality roots.
example {profile : ARM64.LinkProfile} {base} {c : ARM64.Invocation profile base} {out}
    (result : (ARM64.specification profile).result c out) :
    out.cpu.readReg64 .x18 = c.call.cpu.readReg64 .x18 ∧
    out.cpu.vregs = c.call.cpu.vregs ∧ out.cpu.fpsr = c.call.cpu.fpsr ∧
    out.cpu.tpidrEl0 = c.call.cpu.tpidrEl0 ∧ out.fpcr = c.fpcr := by
  exact ⟨result.1.x18, result.1.vectors, result.1.fpsr, result.1.threadPointer, result.2.1⟩

example {profile : X86_64.LinkProfile} {base} {c : X86_64.NativeCall profile base} {out}
    (result : (X86_64.specification profile).result c out) :
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu :=
  result.result.platform

example {base} {c : RISCV64.Invocation base} {out}
    (result : RISCV64.specification.result c out) :
    out.reg 3#5 = c.call.cpu.reg 3#5 ∧ out.reg 4#5 = c.call.cpu.reg 4#5 ∧
    ∃ next, Crypto.RISCV64.SailPort.SystemRegistersAgree c.machine next ∧
      Crypto.RISCV64.SailPort.StateAgrees next out := by
  obtain ⟨next, status⟩ := result
  exact ⟨status.platform _ (.inl rfl), status.platform _ (.inr rfl), next, status.machine, status.state⟩

