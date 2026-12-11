import Proofs.SHA512OneShot.AllEqual

open Crypto.SHA512OneShot
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (sha512)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (nativeInstruction NativeOp)

example : Crypto.Baseline.Stateless.Equal Crypto.SHA512OneShot.ARM64.sha512.requirements :=
  Crypto.SHA512OneShot.ARM64.sha512.equal

example : Crypto.Baseline.Stateless.Equal Crypto.SHA512OneShot.X86_64.sha512.requirements :=
  Crypto.SHA512OneShot.X86_64.sha512.equal

example : Crypto.Baseline.Stateless.Equal Crypto.SHA512OneShot.RISCV64.sha512.requirements :=
  Crypto.SHA512OneShot.RISCV64.sha512.equal

example (message : ByteList) :
    (0, EthLib.Cryptography.Hash.Sha512.hash64 message.bytes) = sha512 message :=
  Crypto.Reference.SHA512Digest.upstream_agrees message

example {base} (call : ARM64.NativeCall base) (env : call.toInvocation.env) events out
    (ran : ARM64.specification.scheduled call env events out) (fpcr : BitVec 32) :
    Crypto.SHA512Final.ARM64.FramedSchedule env 0 ⟨call.state, fpcr⟩ events ⟨out, fpcr⟩ := ran fpcr

example {base} (call : RISCV64.NativeCall base) (env : call.serial.Env) events out :
    RISCV64.specification.scheduled call env events out ↔
      ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
        call.machine call.cpu events next out ∧ StateAgrees next out ∧ SystemRegistersAgree call.machine next := Iff.rfl

example {base} (call : Crypto.SHA512Blocks.X86_64.Caller.Invocation base) (env : call.env) events out :
    X86_64.specification.scheduled call env events out ↔
      Crypto.SHA512Blocks.X86_64.Caller.LinkedSchedule base call.authority env 0 call.cpu events out := Iff.rfl

example {base} (call : ARM64.NativeCall base) :
    ARM64.specification.scope call = call.memory.scope ∧
    ARM64.specification.stepBound call = 16000 * (call.message.bytes.size / 128) + 35200 := ⟨rfl, rfl⟩

example {base} (call : RISCV64.NativeCall base) :
    RISCV64.specification.scope call = call.serial.memory.scope ∧
    RISCV64.specification.stepBound call = 16400 * (call.message.bytes.size / 128) + 44976 := ⟨rfl, rfl⟩

example {base} (call : Crypto.SHA512Blocks.X86_64.Caller.Invocation base) :
    X86_64.specification.scope call = call.scope ∧
    X86_64.specification.stepBound call = 10008 * (call.message.bytes.size / 128) + 25000 := ⟨rfl, rfl⟩

example {base} (call : ARM64.NativeCall base) out (result : ARM64.NativeResult call out) (i : Fin 64) :
    out.mem.read8 (call.state.readReg64 .x1 + BitVec.ofNat 64 i.val) =
      (EthLib.Cryptography.Hash.Sha512.hash64 call.message.bytes)[i.val].toBitVec :=
  result.digest i

example {base} (call : RISCV64.NativeCall base) out (result : RISCV64.NativeResult call out) (i : Fin 64) :
    out.mem.read8 (call.cpu.reg 11#5 + BitVec.ofNat 64 i.val) =
      (EthLib.Cryptography.Hash.Sha512.hash64 call.message.bytes)[i.val].toBitVec :=
  result.digest i

example {base} (call : Crypto.SHA512Blocks.X86_64.Caller.Invocation base) out
    (result : X86_64.NativeResult call out) (i : Fin 64) :
    out.mem.read (call.cpu.regs.get .rsi + BitVec.ofNat 64 i.val) =
      (EthLib.Cryptography.Hash.Sha512.hash64 call.message.bytes)[i.val].toBitVec :=
  result.digest i

example {base} (call : ARM64.NativeCall base) (env : call.toInvocation.env) events out cost
    (observed : ARM64.specification.costed call env () events out cost) :
    cost = events.length ∧ cost ≤ 16000 * (call.message.bytes.size / 128) + 35200 := observed.2

example {base} (call : RISCV64.NativeCall base) (env : call.serial.Env) events out cost
    (observed : RISCV64.specification.costed call env () events out cost) :
    cost = events.length ∧ cost ≤ 16400 * (call.message.bytes.size / 128) + 44976 := observed.2

example {base} (call : Crypto.SHA512Blocks.X86_64.Caller.Invocation base) (env : call.env) events out cost
    (observed : X86_64.specification.costed call env () events out cost) :
    cost = events.length ∧ cost ≤ 10008 * (call.message.bytes.size / 128) + 25000 := observed.2

example {base} (call : ARM64.NativeCall base) out (result : ARM64.NativeResult call out) :
    out.readReg64 .x0 = 0#64 ∧ out.vregs = call.state.vregs :=
  ⟨result.abi.status, result.vectors⟩

example {base} (call : RISCV64.NativeCall base) out (result : RISCV64.NativeResult call out) :
    out.reg 10#5 = 0#64 := result.abi.status

example {base} (call : Crypto.SHA512Blocks.X86_64.Caller.Invocation base) out
    (result : X86_64.NativeResult call out) : out.regs.get .rax = 0#64 := result.abi.status
