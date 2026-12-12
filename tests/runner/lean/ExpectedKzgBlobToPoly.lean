import Proofs.KzgBlobToPoly

set_option autoImplicit false

namespace ExpectedKzgBlobToPoly

open Crypto.Baseline
open Crypto.Kzg.BlobToPoly
open Crypto.RISCV64.SailPort (readGpr SystemRegistersAgree)
open EthLib.Cryptography.Kzg (bytesToBlsFields fieldElementBytes)

example : Stateless.Equal ARM64.kzg_blob_to_poly.requirements := ARM64.kzg_blob_to_poly.equal
example : Stateless.Equal X86_64.kzg_blob_to_poly.requirements := X86_64.kzg_blob_to_poly.equal
example : Stateless.Equal RISCV64.kzg_blob_to_poly.requirements := RISCV64.kzg_blob_to_poly.equal

example {n : Nat} (b : Vector UInt8 (n * 32)) :
    (bytesToBlsFields b).map (·.map Crypto.Kzg.FrInverse.encode) =
      (prefixOutcome 0 (List.ofFn fun i => fieldElementBytes b i)).map List.toArray :=
  reference_outcome b

example {base : Address} (c : ARM64.Invocation base) (out : Arm64.State)
    (result : ARM64.specification.result c out) :
    c.cpu.mem.read64 (c.cpu.readReg64 .x1) = BitVec.ofNat 64 c.n ∧
    out.readReg64 .x0 = status (ARM64.inputs c) ∧
    out.pc = c.cpu.readReg64 .lr ∧ Crypto.ARM64.Imported.ModeledCPUABI c.cpu out ∧
    PinnedResult (ARM64.inputVector (n := c.n) c.cpu.mem (c.cpu.readReg64 .x0))
      (fun i => (Crypto.P256.ModAdd.ARM64.readLimbs out.mem
        (c.cpu.readReg64 .x2 + BitVec.ofNat 64 (32 * i))).value) :=
  ⟨c.count, result.1.status, result.1.returned, result.1.abi, result.2⟩

example {base : Address} (c : X86_64.PhysicalInvocation base) (out : X86.Cpu)
    (result : X86_64.specification.result c out) :
    c.cpu.mem.readSize .q (c.cpu.regs.get .rsi) = BitVec.ofNat 64 c.n ∧
    out.regs.get .rax = status (X86_64.inputs c.borrowed) ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    PinnedResult (X86_64.inputVector (n := c.n) c.cpu.mem (c.cpu.regs.get .rdi))
      (fun i => (Crypto.P256.ModAdd.X86_64.readLimbs out.mem
        (c.cpu.regs.get .rdx + BitVec.ofNat 64 (32 * i))).value) :=
  ⟨c.count, result.1.status, result.1.returned, result.1.stack, result.2⟩

example {base : Address} (c : RISCV64.Invocation base) (env : c.Environment)
    (events : List (List Crypto.RISCV64.Access)) (out : RISCV64.EndState)
    (run : RISCV64.specification.scheduled c env events out)
    (result : RISCV64.specification.result c out) :
    c.cpu.mem.read64 (c.cpu.reg 11#5) = BitVec.ofNat 64 c.n ∧
    out.1.reg 10#5 = status (RISCV64.inputs c) ∧
    out.1.pc = c.cpu.reg 1#5 ∧ out.1.reg 2#5 = c.cpu.reg 2#5 ∧
    readGpr out.2 3#5 = readGpr env.machine 3#5 ∧
    readGpr out.2 4#5 = readGpr env.machine 4#5 ∧ SystemRegistersAgree env.machine out.2 ∧
    PinnedResult (RISCV64.inputVector (n := c.n) c.cpu.mem (c.cpu.reg 10#5))
      (fun i => (Crypto.P256.ModAdd.RISCV64.readLimbs out.1.mem
        (c.cpu.reg 12#5 + BitVec.ofNat 64 (32 * i))).value) := by
  obtain ⟨fixed, system⟩ := RISCV64.sail_fixed_registers run result.1.fixed
  exact ⟨c.count, result.1.status, result.1.returned, result.1.stack,
    fixed _ (by simp), fixed _ (by simp), system, result.2⟩

end ExpectedKzgBlobToPoly
