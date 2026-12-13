import Proofs.BlsG2CompressEqual

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

open Crypto.Baseline

namespace Crypto.BlsG2Compress

example (p : Crypto.BlsG2Neg.Point) :
    reference p =
      EthLib.Cryptography.Bls.G2.compress
        (⟨Crypto.BlsFp6Mul.toFp2 (Crypto.BlsFp6MulV.representative p.x),
          Crypto.BlsFp6Mul.toFp2 (Crypto.BlsFp6MulV.representative p.y),
          Crypto.BlsFp6Mul.toFp2 (Crypto.BlsFp6MulV.representative p.z)⟩ :
          EthLib.Cryptography.Bls.G2) := rfl

open EthLib.Cryptography.Bls (G2 Fp2)

example (p : Crypto.BlsG2Neg.Point) (infinity : (Crypto.BlsG2Affine.decode p).isInfinity = true) :
    reference p = (Vector.replicate 96 (0 : UInt8)).set 0 0xc0 := by
  simp [reference, G2.compress, infinity, G2.infinityBytes]

example (p : Crypto.BlsG2Neg.Point) (finite : (Crypto.BlsG2Affine.decode p).isInfinity = false) :
    let (x, y) := (Crypto.BlsG2Affine.decode p).toAffine
    let bytes : Vector UInt8 96 := ⟨(G2.fp2ToBytes x).data, G2.size_fp2ToBytes x⟩
    let encoded := bytes.set 0 (bytes[0] ||| 0x80)
    reference p = if Fp2.signBit y then encoded.set 0 (encoded[0] ||| 0x20) else encoded := by
  cases sign : Fp2.signBit (Crypto.BlsG2Affine.decode p).toAffine.2 <;> simp [reference, G2.compress, finite, sign]

example (x : Fp2) : G2.fp2ToBytes x = x.c1.toBytesBE ++ x.c0.toBytesBE := rfl

example : Stateless.Equal ARM64.bls_g2_compress.requirements := ARM64.bls_g2_compress.equal
example : Stateless.Equal X86_64.bls_g2_compress.requirements := X86_64.bls_g2_compress.equal
example : Stateless.Equal X86_64.ADX.bls_g2_compress.requirements := X86_64.ADX.bls_g2_compress.equal
example : Stateless.Equal RISCV64.bls_g2_compress.requirements := RISCV64.bls_g2_compress.equal

namespace ARM64

open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

example {base} (c : Caller base) :
    input c.cpu = ⟨c.cpu.readReg64 .x0, 288⟩ ∧ output c.cpu = ⟨c.cpu.readReg64 .x1, 96⟩ ∧
      (frame c.cpu).bytes = 1856 ∧
      specification.stepBound c = 239644 :=
  ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Caller base) (out : Arm64.State) (result : specification.result c out) :
    outputBytes out.mem (c.cpu.readReg64 .x1) = reference (point c.cpu) ∧
      out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu out ∧
      out.status = .Running :=
  ⟨result.bytes, result.status, result.returns, result.abi, result.live⟩

example {base} (c : Caller base) (env : c.Environment)
    (trace : List InstructionObservation) (out : Arm64.State) (run : specification.scheduled c env trace out) :
    LinkedSchedule (imageAt base) env 0 c.cpu trace out ∧
      (∀ fpcr : BitVec 32, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ trace ⟨out, fpcr⟩) ∧
      ∃ serial, LinkedExecution (imageAt base) c.cpu trace serial ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

end ARM64

namespace RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)

example {base} (c : Caller base) :
    input c.cpu = ⟨c.cpu.reg 10#5, 288⟩ ∧ output c.cpu = ⟨c.cpu.reg 11#5, 96⟩ ∧
      (frame c.cpu).bytes = 1968 ∧ specification.stepBound c = 519200 := ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Caller base) :
    c.cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions)) = 0#8 ∧
      c.cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + 1)) = 0#8 :=
  ⟨c.fetchSuffix 0 (by decide), c.fetchSuffix 1 (by decide)⟩

example {base} (c : Caller base) (env : c.Environment) (events : List (List Access)) (out : CPU)
    (run : specification.scheduled c env events out) :
    (∃ final, PhysicalPath env 0 env.machine c.cpu events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree env.machine final) ∧
      ∃ serial, FullPath base c.cpu c.cpu events serial ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

example {base} (c : Caller base) (out : CPU) (result : specification.result c out) :
    outputBytes out.mem (c.cpu.reg 11#5) = reference (point c.cpu) ∧
      out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
      (∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r) ∧
      ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
        out.mem.cells p = c.cpu.mem.cells p :=
  ⟨result.bytes, result.status, result.pc, result.stack, result.saved, result.fixed, result.frame⟩

end RISCV64

namespace X86_64

open Crypto.X86_64 (byteView Event platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsG2Affine.X86_64 (Path ScheduledPath)

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩

example {base} (c : Caller base) :
    input c.cpu = ⟨c.cpu.regs.get .rdi, 288⟩ ∧ output c.cpu = ⟨c.cpu.regs.get .rsi, 96⟩ ∧
      (frame c.cpu).bytes + (incoming c.cpu).bytes = 1792 ∧
      specification.stepBound c = 513451 := ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Caller base) (out : X86.Cpu) (result : specification.result c out) :
    outputBytes (byteView out.mem) (c.cpu.regs.get .rsi) = reference (point c.cpu) ∧
      out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
      out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ platformState out = platformState c.cpu ∧
      out.ms = none ∧
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List X86.GPR), out.regs.get r = c.cpu.regs.get r) := by
  refine ⟨result.bytes, result.status, result.returns, result.stackValue, result.platform, result.live, ?_⟩
  intro r membership
  simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl | rfl
  · exact result.saved ⟨0, by decide⟩
  · exact result.saved ⟨1, by decide⟩
  · exact result.saved ⟨2, by decide⟩
  · exact result.saved ⟨3, by decide⟩
  · exact result.saved ⟨4, by decide⟩
  · exact result.saved ⟨5, by decide⟩

example {base} (c : Caller base) (env : c.Environment) (trace : List Event) (out : X86.Cpu)
    (run : specification.scheduled c env trace out) (result : specification.result c out) :
    (∃ (entry affineOut : X86.Cpu) (core rest : List Event),
      LinkedSchedule (family base) c.authority env 0 c.cpu (affineTrace base c.cpu) entry ∧
      ScheduledPath (affineCall (clip c)).cpu c.authority env (affineTrace base c.cpu).length entry core affineOut ∧
      LinkedSchedule (leaves base) c.authority env ((affineTrace base c.cpu).length + core.length) affineOut rest out ∧
      trace = (affineTrace base c.cpu ++ core) ++ rest ∧
      ∃ (affineSerial serial : X86.Cpu) (rawCore rawRest : List Event),
        trace = (affineTrace base c.cpu ++ rawCore) ++ rawRest ∧
        LinkedReplay (family base) c.authority c.cpu (affineTrace base c.cpu) (affineEntry c.cpu) ∧
        Path (affineCall (clip c)).cpu c.authority (affineEntry c.cpu) rawCore affineSerial ∧
        LinkedReplay (leaves base) c.authority affineSerial rawRest serial ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p) ∧
    outputBytes (byteView out.mem) (c.cpu.regs.get .rsi) = reference (point c.cpu) :=
  ⟨run, result.bytes⟩

end X86_64

namespace X86_64.ADX

open Crypto.X86_64 (byteView Event platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsG2Affine.X86_64 (Path ScheduledPath)

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

example {base} (c : Caller base) :
    input c.cpu = ⟨c.cpu.regs.get .rdi, 288⟩ ∧ output c.cpu = ⟨c.cpu.regs.get .rsi, 96⟩ ∧
      (frame c.cpu).bytes + (incoming c.cpu).bytes = 1792 ∧
      specification.stepBound c = 509233 := ⟨rfl, rfl, rfl, rfl⟩

example {base} (c : Caller base) (out : X86.Cpu) (result : specification.result c out) :
    outputBytes (byteView out.mem) (c.cpu.regs.get .rsi) = reference (point c.cpu) ∧
      out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
      out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ platformState out = platformState c.cpu ∧
      out.ms = none ∧
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List X86.GPR), out.regs.get r = c.cpu.regs.get r) := by
  refine ⟨result.bytes, result.status, result.returns, result.stackValue, result.platform, result.live, ?_⟩
  intro r membership
  simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl | rfl
  · exact result.saved ⟨0, by decide⟩
  · exact result.saved ⟨1, by decide⟩
  · exact result.saved ⟨2, by decide⟩
  · exact result.saved ⟨3, by decide⟩
  · exact result.saved ⟨4, by decide⟩
  · exact result.saved ⟨5, by decide⟩

example {base} (c : Caller base) (env : c.Environment) (trace : List Event) (out : X86.Cpu)
    (run : specification.scheduled c env trace out) (result : specification.result c out) :
    (∃ (entry affineOut : X86.Cpu) (core rest : List Event),
      LinkedSchedule (family base) c.authority env 0 c.cpu (affineTrace base c.cpu) entry ∧
      ScheduledPath (affineCall (clip c)).cpu c.authority env (affineTrace base c.cpu).length entry core affineOut ∧
      LinkedSchedule (leaves base) c.authority env ((affineTrace base c.cpu).length + core.length) affineOut rest out ∧
      trace = (affineTrace base c.cpu ++ core) ++ rest ∧
      ∃ (affineSerial serial : X86.Cpu) (rawCore rawRest : List Event),
        trace = (affineTrace base c.cpu ++ rawCore) ++ rawRest ∧
        LinkedReplay (family base) c.authority c.cpu (affineTrace base c.cpu) (affineEntry c.cpu) ∧
        Path (affineCall (clip c)).cpu c.authority (affineEntry c.cpu) rawCore affineSerial ∧
        LinkedReplay (leaves base) c.authority affineSerial rawRest serial ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p) ∧
    outputBytes (byteView out.mem) (c.cpu.regs.get .rsi) = reference (point c.cpu) :=
  ⟨run, result.bytes⟩

end X86_64.ADX

end Crypto.BlsG2Compress
