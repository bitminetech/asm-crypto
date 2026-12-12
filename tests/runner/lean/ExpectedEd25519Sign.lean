import Proofs.Ed25519Sign

namespace ARMExpected

open Crypto.Baseline Crypto.Ed25519.Sign.ARM64
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt)
open Crypto.ARM64.Imported
open Crypto.Reference.Ed25519SignRFC (reference)

example (profile : Crypto.Ed25519.Hash.ARM64.LinkProfile) :
    Stateless.Equal (ed25519_sign.requirements profile) :=
  ed25519_sign.equal profile

example {profile base} (call : Invocation profile base) (out : Arm64.State) (claim : Result call out) :
    ((out.readReg64 .x0).toNat,
      blockAt out.mem (call.cpu.readReg64 .x2) ++ blockAt out.mem (call.cpu.readReg64 .x2 + 32#64)) =
      reference call.input.seed call.input.message.bytes ∧
    out.sp = call.cpu.sp ∧ out.pc = call.cpu.readReg64 .lr ∧ out.readReg64 .x0 = 0#64 ∧
    out.readReg64 .x18 = call.cpu.readReg64 .x18 ∧ out.vregs = call.cpu.vregs ∧
    out.fpsr = call.cpu.fpsr ∧ out.tpidrEl0 = call.cpu.tpidrEl0 :=
  ⟨claim.signature.value, claim.signature.abi.stack, claim.signature.abi.link, claim.signature.abi.status,
    claim.platform.platform, claim.platform.vectors, claim.platform.fpsr, claim.platform.tls⟩

end ARMExpected

namespace X86Expected

open X86 Crypto.Baseline Crypto.Ed25519.Sign.X86_64
open Crypto.X86_64 (Environment ReportedAccess savedReg platformState)
open Crypto.Ed25519.ScalarReduce.X86_64 (blockAt)
open Crypto.Reference.Ed25519SignRFC (reference)

example (profile : LinkProfile) : Stateless.Equal (ed25519_sign.requirements profile) :=
  ed25519_sign.equal profile

example {profile base scope s t}
    (a : RootInput profile base scope s) (b : RootInput profile base scope t)
    (same : PubliclyAgrees a b) (envA envB : Environment scope) (tickA tickB : Nat) :
    ∃ u v events, Schedule envA tickA s events u ∧ Schedule envB tickB t events v ∧
      Result a u ∧ Result b v ∧ events.length ≤ limit a.message.bytes.size ∧
      (∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) :=
  pairedSchedule a b same envA envB tickA tickB

set_option maxHeartbeats 2000000 in
example {profile base scope s out} (a : RootInput profile base scope s) (r : Result a out) :
    ((out.regs.get .rax).toNat,
      blockAt out.mem (s.regs.get .rdx) ++ blockAt out.mem (s.regs.get .rdx + 32#64)) =
      reference a.seed a.message.bytes ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rax = 0#64 ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    out.fsBase = s.fsBase ∧ out.gsBase = s.gsBase ∧ out.xmm = s.xmm ∧ out.mxcsr = s.mxcsr :=
  by
    refine ⟨?_, r.stack, r.pc, r.status, r.regs, congrArg Prod.fst r.platform,
      congrArg (·.2.1) r.platform, congrArg (·.2.2.1) r.platform, congrArg (·.2.2.2.1) r.platform⟩
    simpa only [signatureBytes, signatureBlock, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] using r.signature

end X86Expected

namespace RISCVExpected

open Crypto.Baseline Crypto.Ed25519.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Run)
open Crypto.Reference.Ed25519SignRFC (reference)

example : Stateless.Equal ed25519_sign.requirements := ed25519_sign.equal

example {base} (call : Invocation base) (env : call.Env) events (out : CPU × Machine)
    (claim : execution call env events out) :
    Run env.ambient 0 env.machine call.cpu events out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 ∧
    readGpr out.2 3 = readGpr env.machine 3 ∧ readGpr out.2 4 = readGpr env.machine 4 := claim

example {base} (call : Invocation base) (out : CPU) (claim : Result call out) :
    (out.reg 10#5).toNat = (reference call.seed.seed call.hashes.hash.message.bytes).1 ∧
    (∀ i : Fin 64, out.mem.read8 (call.cpu.reg 12#5 + BitVec.ofNat 64 i.val) =
      (reference call.seed.seed call.hashes.hash.message.bytes).2[i.val].toBitVec) ∧
    out.pc = call.cpu.reg 1#5 ∧ out.reg 2#5 = call.cpu.reg 2#5 := by
  rw [claim.status]
  exact ⟨rfl, claim.signature, claim.returns, claim.stack⟩

example {base} (a b : Invocation base) (same : a.PubliclyAgrees b) (ea : a.Env) (eb : b.Env) :
    ∃ outA outB events, execution a ea events outA ∧ execution b eb events outB ∧
      Result a outA.1 ∧ Result b outB.1 ∧ events.length ≤ 40000 * a.hashes.hash.message.bytes.size + 6100000 ∧
      Owned a.scope events ∧ Owned b.scope events :=
  pairedSchedule a b same ea eb

end RISCVExpected
