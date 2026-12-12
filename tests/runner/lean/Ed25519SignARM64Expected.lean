import Proofs.Ed25519Sign.ARM64Equal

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
