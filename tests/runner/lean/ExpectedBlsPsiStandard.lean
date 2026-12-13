import Proofs.BlsPsiEqual

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

open Crypto.Baseline
open Crypto.BlsPsi2 (readState)

namespace Crypto.BlsPsi

example (p : Crypto.BlsG2Neg.Point) :
    reference p = Crypto.BlsPsi2.encode
      (EthLib.Cryptography.Bls.HashToCurve.psi (Crypto.BlsG2Affine.decode p)) := rfl

example (p : Crypto.BlsG2Neg.Point) (inf : (Crypto.BlsG2Affine.decode p).z.isZero = true) :
    reference p = Crypto.BlsPsi2.encode (Crypto.BlsG2Affine.decode p) := by
  simp only [reference, EthLib.Cryptography.Bls.HashToCurve.psi, inf, if_true]

example : Stateless.Equal ARM64.bls_psi.requirements := ARM64.bls_psi.equal
example : Stateless.Equal X86_64.bls_psi.requirements := X86_64.bls_psi.equal
example : Stateless.Equal X86_64.ADX.bls_psi.requirements := X86_64.ADX.bls_psi.equal
example : Stateless.Equal RISCV64.bls_psi.requirements := RISCV64.bls_psi.equal

namespace ARM64
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

example {base} (c : Invocation base) :
    pointArea c.cpu = ⟨c.cpu.readReg64 .x0, 288⟩ ∧ (pointArea c.cpu).base.toNat % 8 = 0 ∧
    resultArea c.cpu = ⟨c.cpu.readReg64 .x1, 288⟩ ∧ (resultArea c.cpu).base.toNat % 8 = 0 ∧
    (resultArea c.cpu).Disjoint (pointArea c.cpu) ∧ (frame c.cpu).bytes = 1936 ∧
    specification.stepBound c = 240189 :=
  ⟨rfl, c.alignedPoint, rfl, c.alignedResult, c.resultPoint, rfl, rfl⟩

example {base} (c : Invocation base) (out : Arm64.State) (result : specification.result c out) :
    readState out.mem (c.cpu.readReg64 .x1) = reference (originalPoint c.cpu) ∧
      out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
      out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
      ModeledCPUABI c.cpu out ∧ out.status = .Running :=
  ⟨result.value, result.status, result.returns, result.abi.stack,
    result.abi.x18_to_x30 ⟨18, by decide⟩ (by decide), result.abi.vectors, result.abi, result.live⟩

example {base} (c : Invocation base) (env : c.Environment)
    (trace : List InstructionObservation) (out : Arm64.State) (run : specification.scheduled c env trace out) :
    LinkedSchedule (imageAt base) env 0 c.cpu trace out ∧
      (∀ fpcr : BitVec 32, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ trace ⟨out, fpcr⟩) ∧
      ∃ serial, LinkedExecution (imageAt base) c.cpu trace serial ∧
        readState serial.mem (c.cpu.readReg64 .x1) = reference (originalPoint c.cpu) ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run
end ARM64

namespace RISCV64
open Crypto.RISCV64 (CPU Access Reg)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsG2Affine.RISCV64 (SailPath)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree RAMWindow)

example {base} (c : Caller base) :
    pointArea c.cpu = ⟨c.cpu.reg 10#5, 288⟩ ∧ (pointArea c.cpu).base.toNat % 8 = 0 ∧
    resultArea c.cpu = ⟨c.cpu.reg 11#5, 288⟩ ∧ (resultArea c.cpu).base.toNat % 8 = 0 ∧
    (resultArea c.cpu).Disjoint (pointArea c.cpu) ∧ (frame c.cpu).bytes = 2048 ∧
    specification.stepBound c = 522151 :=
  ⟨rfl, c.point.aligned, rfl, c.result.aligned, c.resultPoint, rfl, rfl⟩

example {base} (c : Caller base) :
    c.cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions)) = 0x00#8 ∧
      c.cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + 1)) = 0x00#8 :=
  ⟨c.fetchSuffix 0 (by decide), c.fetchSuffix 1 (by decide)⟩

example {base} (c : Caller base) (env : c.Environment) (trace : List (List Access)) (out : CPU)
    (run : specification.scheduled c env trace out) :
    (∃ final, SailPath env.schedule (affineInverseBase base c.cpu) 0 env.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
      ∃ serial, FullPath base c.cpu c.cpu trace serial ∧
        readState serial.mem (c.cpu.reg 11#5) = reference (originalPoint c.cpu) ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

example {base} (c : Caller base) (env : c.Environment) :
    ∀ p, (scope base c.cpu).protected p → RAMWindow p 1 := env.ram

example {base} (c : Caller base) (out : CPU) (result : specification.result c out) :
    readState out.mem (c.cpu.reg 11#5) = reference (originalPoint c.cpu) ∧
      out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
      out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
      ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
        out.mem.cells p = c.cpu.mem.cells p :=
  ⟨result.value, result.status, result.returns, result.stack, result.regs,
    result.platform.1, result.platform.2, fun p h away =>
      result.frame p h (fun hit => away (.inr hit)) (fun hit => away (.inl hit))⟩
end RISCV64

namespace X86_64
open Crypto.X86_64 (byteView Event platformState)
local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩

example {base} (c : Caller base) :
    pointArea c.cpu = ⟨c.cpu.regs.get .rdi, 288⟩ ∧ (pointArea c.cpu).base.toNat % 8 = 0 ∧
    resultArea c.cpu = ⟨c.cpu.regs.get .rsi, 288⟩ ∧ (resultArea c.cpu).base.toNat % 8 = 0 ∧
    (resultArea c.cpu).Disjoint (pointArea c.cpu) ∧
    (frame c.cpu).bytes + (incoming c.cpu).bytes = 1872 ∧ specification.stepBound c = 515691 :=
  ⟨rfl, c.pointAligned, rfl, c.resultAligned, c.resultPoint, rfl, rfl⟩

example {base} (c : Caller base) (out : X86.Cpu) (result : specification.result c out) :
    readState (byteView out.mem) (c.cpu.regs.get .rsi) = reference (originalPoint c.cpu) ∧
      out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
      out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ platformState out = platformState c.cpu ∧
      out.ms = none ∧
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List X86.GPR), out.regs.get r = c.cpu.regs.get r) ∧
      ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
        out.mem.read p = c.cpu.mem.read p := by
  refine ⟨result.value, result.status, result.returns, result.stack, result.platform, result.live, ?_, ?_⟩
  · intro r membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl
    · exact result.saved ⟨0, by decide⟩
    · exact result.saved ⟨1, by decide⟩
    · exact result.saved ⟨2, by decide⟩
    · exact result.saved ⟨3, by decide⟩
    · exact result.saved ⟨4, by decide⟩
    · exact result.saved ⟨5, by decide⟩
  · intro p h away
    exact result.frame p h (fun hit => away (.inr hit)) (fun hit => away (.inl hit))

example {base} (c : Caller base) (env : c.Environment) (trace : List Event) (out : X86.Cpu)
    (run : specification.scheduled c env trace out) (result : specification.result c out) :
    (AmbientSchedule base c.authority env 0 c.cpu trace out ∧
      ∃ serial, AmbientNative base c.authority c.cpu trace serial ∧
        readState (byteView serial.mem) (c.cpu.regs.get .rsi) = reference (originalPoint c.cpu) ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p) ∧
    readState (byteView out.mem) (c.cpu.regs.get .rsi) = reference (originalPoint c.cpu) :=
  ⟨run, result.value⟩
end X86_64

namespace X86_64.ADX
open Crypto.X86_64 (byteView Event platformState)
local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

example {base} (c : Caller base) :
    pointArea c.cpu = ⟨c.cpu.regs.get .rdi, 288⟩ ∧ (pointArea c.cpu).base.toNat % 8 = 0 ∧
    resultArea c.cpu = ⟨c.cpu.regs.get .rsi, 288⟩ ∧ (resultArea c.cpu).base.toNat % 8 = 0 ∧
    (resultArea c.cpu).Disjoint (pointArea c.cpu) ∧
    (frame c.cpu).bytes + (incoming c.cpu).bytes = 1872 ∧ specification.stepBound c = 511029 :=
  ⟨rfl, c.pointAligned, rfl, c.resultAligned, c.resultPoint, rfl, rfl⟩

example {base} (c : Caller base) (out : X86.Cpu) (result : specification.result c out) :
    readState (byteView out.mem) (c.cpu.regs.get .rsi) = reference (originalPoint c.cpu) ∧
      out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
      out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ platformState out = platformState c.cpu ∧
      out.ms = none ∧
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List X86.GPR), out.regs.get r = c.cpu.regs.get r) ∧
      ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
        out.mem.read p = c.cpu.mem.read p := by
  refine ⟨result.value, result.status, result.returns, result.stack, result.platform, result.live, ?_, ?_⟩
  · intro r membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl
    · exact result.saved ⟨0, by decide⟩
    · exact result.saved ⟨1, by decide⟩
    · exact result.saved ⟨2, by decide⟩
    · exact result.saved ⟨3, by decide⟩
    · exact result.saved ⟨4, by decide⟩
    · exact result.saved ⟨5, by decide⟩
  · intro p h away
    exact result.frame p h (fun hit => away (.inr hit)) (fun hit => away (.inl hit))

example {base} (c : Caller base) (env : c.Environment) (trace : List Event) (out : X86.Cpu)
    (run : specification.scheduled c env trace out) (result : specification.result c out) :
    (AmbientSchedule base c.authority env 0 c.cpu trace out ∧
      ∃ serial, AmbientNative base c.authority c.cpu trace serial ∧
        readState (byteView serial.mem) (c.cpu.regs.get .rsi) = reference (originalPoint c.cpu) ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p) ∧
    readState (byteView out.mem) (c.cpu.regs.get .rsi) = reference (originalPoint c.cpu) :=
  ⟨run, result.value⟩
end X86_64.ADX

end Crypto.BlsPsi
