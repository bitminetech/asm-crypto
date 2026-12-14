import Proofs.P256PointLoadEqual

namespace Crypto.P256.PointLoad

open Crypto.Baseline
open EthLib.Cryptography.Secp256r1 (Point)
open EthLib.Base.ByteOrder (toLE)

private def expected (v : Vector UInt8 65) : Option (Vector UInt8 96) :=
  (Point.decodeUncompressed ⟨v.toArray⟩).bind fun
    | .infinity => none
    | .affine x y =>
      let limb := fun n : Nat => toLE 32 (n * 2^256 % EthLib.Cryptography.Secp256r1.Fp.modulus)
      some (limb x.val ++ limb y.val ++ limb 1)

private def matchesPoint (key : Vector UInt8 65) (status : BitVec 64) (output : Vector UInt8 96) : Prop :=
  match expected key with
  | none => status = 5#64
  | some bytes => status = 0#64 ∧ output = bytes

example (v : Vector UInt8 65) : reference v = expected v := reference_is_ethlib v

namespace ARM64

open Crypto.ARM64.Imported (ModeledCPUABI)
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

example : Stateless.Equal p256_point_load.requirements := p256_point_load.equal

example {base} (c : Resources base) :
    (inputAt c.cpu).bytes = 65 ∧ (outputAt c.cpu).bytes = 96 ∧
    (stackAt c.cpu).base = c.cpu.sp - 224#64 ∧ (stackAt c.cpu).bytes = 224 ∧
    specification.stepBound c = 2200 := ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Resources base) (out : Arm64.State) (r : specification.result c out) :
    matchesPoint (bytesAt c.cpu.mem (c.cpu.readReg64 .x0)) (out.readReg64 .x0)
      (outputPoint out (c.cpu.readReg64 .x1)) ∧
    out.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu out ∧
    out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.sp = c.cpu.sp ∧
    (∀ p, (borrowScope base c.cpu).shared p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.functional, r.returnPC, r.abi, r.abi.x18_to_x30 ⟨18, by decide⟩ (by decide), r.abi.stack, r.frame⟩

example {base} (c : Resources base) (env : c.Environment) (trace out)
    (run : specification.scheduled c env trace out) :
    ∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ trace ⟨out, fpcr⟩ := run.2.1

end ARM64

namespace X86_64

open Crypto.X86_64 (byteView platformState savedReg)

example : Stateless.Equal p256_point_load.requirements := p256_point_load.equal

example {base} (c : Resources base) :
    (inputAt c.cpu).bytes = 65 ∧ (outputAt c.cpu).bytes = 96 ∧
    (stackAt c.cpu).base = c.cpu.regs.get .rsp - 240#64 ∧ (stackAt c.cpu).bytes = 240 ∧
    specification.stepBound c = 2000 := ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Resources base) (out : X86.Cpu) (r : specification.result c out) :
    matchesPoint (bytesAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) (out.regs.get .rax)
      (output_bytes (byteView out.mem) (c.cpu.regs.get .rsi)) ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ platformState out = platformState c.cpu ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    (∀ p, (borrowScope base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.functional, r.returns, r.stack, r.platform, r.saved, r.frame⟩

end X86_64

namespace RISCV64

open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example : Stateless.Equal p256_point_load.requirements := p256_point_load.equal

example {base} (c : Resources base) :
    (inputAt c.cpu).bytes = 65 ∧ (outputAt c.cpu).bytes = 96 ∧
    (stackAt c.cpu).base = c.cpu.reg 2 - 272#64 ∧ (stackAt c.cpu).bytes = 272 ∧
    specification.stepBound c = 2700 := ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Resources base) (out : Crypto.RISCV64.CPU) (r : specification.result c out) :
    matchesPoint (bytesAt c.cpu.mem (c.cpu.reg 10)) (out.reg 10) (output_bytes out.mem (c.cpu.reg 11)) ∧
    out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    (∀ p, (borrowScope base c.cpu).shared p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.functional, r.returns, r.stack, r.platform _ (.inl rfl), r.platform _ (.inr rfl), r.saved, r.frame⟩

example {base} (c : Resources base) (env : c.Environment) (trace out)
    (run : specification.scheduled c env trace out) :
    ∃ final, SailPath env.schedule 0 env.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final := run.1

end RISCV64
end Crypto.P256.PointLoad
