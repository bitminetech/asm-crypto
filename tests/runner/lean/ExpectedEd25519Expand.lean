import Proofs.Ed25519Expand.AllEqual

open Crypto.Baseline
open Crypto.Ed25519.Expand
open Crypto.Reference.Ed25519ExpandRFC (reference)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (nativeInstruction NativeOp)

example (profile : X86_64.LinkProfile) : Stateless.Equal (X86_64.ed25519_expand.requirements profile) :=
  X86_64.ed25519_expand.equal profile

example (profile : ARM64.LinkProfile) : Stateless.Equal (ARM64.ed25519_expand.requirements profile) :=
  ARM64.ed25519_expand.equal profile

example : Stateless.Equal RISCV64.ed25519_expand.requirements :=
  RISCV64.ed25519_expand.equal

example {base profile} (call : ARM64.Invocation base profile) (env : call.env) events out
    (ran : (ARM64.specification profile).scheduled call env events out) (fpcr : BitVec 32) :
    Crypto.SHA512Final.ARM64.FramedSchedule env 0 ⟨call.cpu, fpcr⟩ events ⟨out, fpcr⟩ := ran fpcr

example {base} (call : RISCV64.Invocation base) (env : call.Env) events out :
    RISCV64.specification.scheduled call env events out ↔
      ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
        call.machine call.cpu events next out ∧ StateAgrees next out ∧ SystemRegistersAgree call.machine next := Iff.rfl

example {base profile} (call : X86_64.Invocation base profile) (env : Crypto.X86_64.Environment call.scope)
    events out :
    (X86_64.specification profile).scheduled call env events out ↔
      X86_64.Schedule profile base call.authority env 0 call.cpu events out := Iff.rfl

example {base profile} (call : ARM64.Invocation base profile) (out : Arm64.State)
    (result : ARM64.NativeResult call out) (i : Fin 32) :
    out.readReg64 .x0 = 0#64 ∧ out.vregs = call.cpu.vregs ∧
    out.mem.read8 (call.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) = (reference call.seed).1[i.val].toBitVec ∧
    out.mem.read8 (call.cpu.readReg64 .x1 + BitVec.ofNat 64 (32 + i.val)) = (reference call.seed).2[i.val].toBitVec :=
  ⟨result.abi.status, result.vectors, result.scalar i, result.noncePrefix i⟩

example {base profile} (call : X86_64.Invocation base profile) (out : X86.Cpu)
    (result : X86_64.NativeResult call out) (i : Fin 32) :
    out.regs.get .rax = 0#64 ∧
    out.mem.read (call.cpu.regs.get .rsi + BitVec.ofNat 64 i.val) = (reference call.seed).1[i.val].toBitVec ∧
    out.mem.read (call.cpu.regs.get .rsi + BitVec.ofNat 64 (32 + i.val)) = (reference call.seed).2[i.val].toBitVec :=
  ⟨result.abi.status, result.scalar i, result.noncePrefix i⟩

example {base} (call : RISCV64.Invocation base) (out : Crypto.RISCV64.CPU)
    (result : RISCV64.NativeResult call out) (i : Fin 32) :
    out.reg 10#5 = 0#64 ∧
    out.mem.read8 (call.cpu.reg 11#5 + BitVec.ofNat 64 i.val) = (reference call.seed).1[i.val].toBitVec ∧
    out.mem.read8 (call.cpu.reg 11#5 + BitVec.ofNat 64 (32 + i.val)) = (reference call.seed).2[i.val].toBitVec :=
  ⟨result.abi.status, result.scalar i, result.noncePrefix i⟩

example (seed : Vector UInt8 32) :
    EthLib.Cryptography.Hash.Sha512.hash64 ⟨seed.toArray⟩ = Crypto.Reference.SHA512Block.hashSeed seed :=
  sha512_seed seed

example (seed : Vector UInt8 32) :
    reference seed = (Crypto.Ed25519.PublicKey.prunedBytes (Crypto.Reference.SHA512Block.hashSeed seed),
      Vector.ofFn fun i : Fin 32 => (Crypto.Reference.SHA512Block.hashSeed seed)[32 + i.val]!) :=
  rfc_agrees seed
