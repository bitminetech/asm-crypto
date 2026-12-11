import Proofs.SHA512Update.ARM64Equal
import Proofs.SHA512Update.X86Equal
import Proofs.SHA512Update.RISCV64Equal

open Crypto.Baseline
open Crypto.SHA512Update

example : Stateless.Equal ARM64.specification.requirements := ARM64.sha512_update.equal
example : Stateless.Equal X86_64.specification.requirements := X86_64.sha512_update.equal
example : Stateless.Equal RISCV64.specification.requirements := RISCV64.sha512_update.equal

example {base} (call : ARM64.Invocation base) (env : call.env) events out
    (ran : ARM64.specification.scheduled call env events out) (fpcr : BitVec 32) :
    Crypto.SHA512Final.ARM64.FramedSchedule env 0 ⟨call.actual, fpcr⟩ events ⟨out, fpcr⟩ :=
  ran fpcr

example {base} (call : ARM64.Invocation base) :
    ARM64.specification.scope call = ARM64.updateScope base call.view call.extent ∧
    ARM64.specification.stepBound call = 18000 * call.message.bytes.size + 18000 :=
  ⟨rfl, rfl⟩

example {base} (a b : ARM64.Invocation base) :
    ARM64.specification.samePublic a b = ARM64.PublicEntry a.view b.view := rfl

example {base} (call : X86_64.Invocation base) :
    X86_64.specification.scope call = X86_64.updateScope base call.view call.extent ∧
    X86_64.specification.stepBound call = 16000 * call.message.bytes.size + 15000 :=
  ⟨rfl, rfl⟩

example {base} (a b : X86_64.Invocation base) :
    X86_64.specification.samePublic a b = X86_64.PublicEntry a.view b.view := rfl

example {base} (call : RISCV64.Invocation base) :
    RISCV64.specification.scope call = RISCV64.updateScope base call.serial call.extent ∧
    RISCV64.specification.stepBound call = 20000 * call.message.bytes.size + 22000 :=
  ⟨rfl, rfl⟩

example {base} (a b : RISCV64.Invocation base) :
    RISCV64.specification.samePublic a b = RISCV64.PublicEntry a.serial b.serial := rfl

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (nativeInstruction NativeOp)

example {base} (call : RISCV64.Invocation base) (env : call.Env) events out :
    RISCV64.specification.scheduled call env events out ↔
      ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
        call.machine call.actual events next out ∧ StateAgrees next out ∧ SystemRegistersAgree call.machine next :=
  Iff.rfl

open X86
open Crypto.SHA512Blocks.X86_64.Caller (LinkedSchedule)

example {base} (call : X86_64.Invocation base) (env : call.env) events out :
    X86_64.specification.scheduled call env events out ↔
      LinkedSchedule (base - 176#64) call.rights env 0 {call.view with mem := call.memory} events out :=
  Iff.rfl

example {base} (call : X86_64.Invocation base) :
    X86_64.CallerGrants base call.rights call.view call.message call.extent := call.caller

example {base} (call : ARM64.Invocation base) :
    Crypto.ARM64.Imported.SameCellsOn call.scope.protected call.view.mem
      (Crypto.BlsFpSqrt.ARM64.Restricted.restrictMem call.scope call.actual.mem) := call.cells

example {base} (call : RISCV64.Invocation base) :
    BorrowAgreement call.scope.protected call.serial
      (Crypto.BlsFpSqrt.ARM64.Restricted.view call.scope call.actual) := call.projected

open Crypto.Reference.SHA512Update
open Crypto.Reference.SHA512Blocks (fromEthLib toEthLib)

example (input : Crypto.Reference.SHA512Final.Input) (message : Array UInt8) :
    let bytes : ByteArray := ⟨pending input message⟩
    fromEthLib (EthLib.Cryptography.Hash.Sha512.chain bytes (bytes.size / 128) 0
      (by change 0 + 128 * (bytes.size / 128) ≤ bytes.size; omega) (toEthLib input.chain)) =
      chain input message := seeded_chain_agrees input message

example {base} (call : ARM64.Invocation base) out
    (result : ARM64.specification.result call out) :
    Crypto.SHA512Blocks.ARM64.Caller.OrdinaryABI call.actual out ∧
    ARM64.StateMatches (out.mem) (call.view.readReg64 .x0)
      (updateByteList (ARM64.readInput (call.view.mem) (call.view.readReg64 .x0)) call.message call.fit).2 ∧
    (ARM64.readInput (out.mem) (call.view.readReg64 .x0)).chain =
      ethLibChain (ARM64.readInput (call.view.mem) (call.view.readReg64 .x0)) call.message.bytes.data ∧
    (∀ p, call.scope.shared p → ¬call.scope.exclusive p → out.mem.cells p = call.actual.mem.cells p) :=
  ⟨result.abi, result.value, result.ethereum, result.frame⟩

example {base} (call : X86_64.Invocation base) out
    (result : X86_64.specification.result call out) :
    X86_64.CallerABI {call.view with mem := call.memory} out ∧
    ARM64.StateMatches (Crypto.X86_64.byteView out.mem) (call.view.regs.get .rdi)
      (updateByteList (ARM64.readInput (Crypto.X86_64.byteView call.view.mem) (call.view.regs.get .rdi)) call.message call.fit).2 ∧
    (ARM64.readInput (Crypto.X86_64.byteView out.mem) (call.view.regs.get .rdi)).chain =
      ethLibChain (ARM64.readInput (Crypto.X86_64.byteView call.view.mem) (call.view.regs.get .rdi)) call.message.bytes.data ∧
    (∀ p, call.scope.shared p → ¬call.scope.exclusive p → out.mem.read p = call.memory.read p) :=
  ⟨result.abi, result.value, result.ethereum, result.frame⟩

example {base} (call : RISCV64.Invocation base) out
    (result : RISCV64.specification.result call out) :
    RISCV64.CallerABI call.actual out ∧
    ARM64.StateMatches (out.mem) (call.serial.reg 10#5)
      (updateByteList (ARM64.readInput (call.serial.mem) (call.serial.reg 10#5)) call.message call.fit).2 ∧
    (ARM64.readInput (out.mem) (call.serial.reg 10#5)).chain =
      ethLibChain (ARM64.readInput (call.serial.mem) (call.serial.reg 10#5)) call.message.bytes.data ∧
    (∀ p, call.scope.shared p → ¬call.scope.exclusive p → out.mem.cells p = call.actual.mem.cells p) :=
  ⟨result.abi, result.value, result.ethereum, result.frame⟩
