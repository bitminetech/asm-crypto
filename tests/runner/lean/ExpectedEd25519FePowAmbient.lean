import Proofs.Ed25519FePow.AllEqual

open Crypto.Baseline
open Crypto.Ed25519.FePow (foldedReference)
open EthLib.Base.ByteOrder (ofLE)

namespace Crypto.Ed25519.FePow.ARM64

open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)

example : Stateless.Equal ed25519_fe_pow.requirements :=
  ed25519_fe_pow.equal

example {base} (c : Call base) (out : Arm64.State) (h : ScheduledResult c out) :
    fieldAt out (outputArea c.cpu).base = foldedReference (fieldAt c.cpu (inputArea c.cpu).base) (exponent c.cpu) ∧
    ofLE (fieldAt out (outputArea c.cpu).base) % (2 ^ 255 - 19) =
      ofLE (fieldAt c.cpu (inputArea c.cpu).base) ^ ofLE (exponent c.cpu) % (2 ^ 255 - 19) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.readReg64 .x0 = 0#64 ∧
    out.status = .Running ∧ ModeledCPUABI c.cpu out ∧
    ∀ p, (borrow base c.cpu).protected p → ¬(stackArea c.cpu).Contains p →
      ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p :=
  ⟨h.exact, h.residue, h.returns, h.success, h.active, h.abi, h.frame⟩

example {base} (c : Call base) (env : c.Environment) (trace : List InstructionObservation) (out : Arm64.State)
    (h : specification.scheduled c env trace out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu trace out := h

example {base} (c : Call base) :
    (stackArea c.cpu).bytes = 256 ∧ specification.stepBound c = 81376 := ⟨rfl, rfl⟩

end Crypto.Ed25519.FePow.ARM64

namespace Crypto.Ed25519.FePow.X86_64
open Crypto.X86_64 (platformState savedReg)

example : Stateless.Equal ed25519_fe_pow.requirements :=
  ed25519_fe_pow.equal

example {base} (c : Caller base) (out : X86.Cpu) (h : c.Result out) :
    fieldAt out (outputArea c.cpu).base =
      foldedReference (fieldAt c.cpu (inputArea c.cpu).base) (fieldAt c.cpu (exponentArea c.cpu).base) ∧
    ofLE (fieldAt out (outputArea c.cpu).base) % (2 ^ 255 - 19) =
      ofLE (fieldAt c.cpu (inputArea c.cpu).base) ^ ofLE (fieldAt c.cpu (exponentArea c.cpu).base) % (2 ^ 255 - 19) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧ platformState out = platformState c.cpu ∧
    ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p :=
  ⟨h.value, h.residue, h.status, h.pc, h.sp, h.live, h.callee, h.machine, h.frame⟩

example {base} (c : Caller base) (env : c.Environment) (trace : List Crypto.X86_64.Event) (out : X86.Cpu)
    (h : specification.scheduled c env trace out) :
    LinkedSchedule base (callAuthority c) env 0 c.cpu trace out := h

example {base} (c : Caller base) :
    (stackArea c.cpu).bytes = 232 ∧ (returnArea c.cpu).bytes = 8 ∧
    specification.stepBound c = 102039 := ⟨rfl, rfl, rfl⟩

end Crypto.Ed25519.FePow.X86_64

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.RISCV64.SailPort (OpSchedule StateAgrees SystemRegistersAgree)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example : Stateless.Equal ed25519_fe_pow.requirements :=
  ed25519_fe_pow.equal

example {base} (c : Call base) (out : CPU) (h : Result c out) :
    fieldAt out (c.cpu.reg 12#5) = foldedReference (fieldAt c.cpu (c.cpu.reg 10#5)) (fieldAt c.cpu (c.cpu.reg 11#5)) ∧
    ofLE (fieldAt out (c.cpu.reg 12#5)) % (2 ^ 255 - 19) =
      ofLE (fieldAt c.cpu (c.cpu.reg 10#5)) ^ ofLE (fieldAt c.cpu (c.cpu.reg 11#5)) % (2 ^ 255 - 19) ∧
    out.reg 10#5 = 0#64 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    (∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r) ∧
    ∀ p, (scope base c.cpu).shared p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p :=
  ⟨h.exactBytes, h.value, h.status, h.returns, h.stack, h.saved, h.platform, h.shared⟩

example {base} (c : Call base) (env : c.Environment) (trace : List (List Access)) (out : CPU)
    (h : specification.scheduled c env trace out) :
    (∃ final, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
      env.machine c.cpu trace final out ∧ StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    ∃ serial, BorrowedSailTrace (scope base c.cpu).protected c.cpu trace serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := h

example {base} (c : Call base) :
    (stackRegion c.cpu).bytes = 272 ∧ specification.stepBound c = 127554 := ⟨rfl, rfl⟩

end Crypto.Ed25519.FePow.RISCV64
