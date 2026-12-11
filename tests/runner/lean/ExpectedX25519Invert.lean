import Proofs.X25519Invert

open Crypto.Baseline
open Crypto.X25519.Add (FieldElement)
open EthLib.Base.ByteOrder (ofLE)

namespace Crypto.X25519.Invert

example (a : FieldElement) : ofLE (resultBytes a) = representative a := resultBytes_value a

example (a : FieldElement) :
    Crypto.X25519.Mul.Standard.fieldValue (resultBytes a) = reference a := resultBytes_field a

namespace ARM64

example : BorrowedState.Equal x25519_invert.requirements := x25519_invert.equal

example {base} (c : Invocation base) (out : FullState) (r : specification.result c out) :
    out.cpu.readReg64 .x0 = 0 ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
    Crypto.ARM64.Imported.ModeledCPUABI c.cpu out.cpu ∧ out.fpcr = c.fpcr ∧
    ofLE (outputWords c.cpu out.cpu).bytes = representative (inputWords c.cpu).bytes ∧
    Crypto.X25519.Mul.Standard.fieldValue (outputWords c.cpu out.cpu).bytes = reference (inputWords c.cpu).bytes ∧
    (∀ p, (invertScope base c.cpu).protected p → ¬(outputRegionOf c.cpu).Contains p →
      ¬(stackRegionOf c.cpu).Contains p → out.cpu.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.1.success, r.1.pc, r.1.live, r.1.abi, r.2, r.1.exactValue, r.1.fieldValue, r.1.outside⟩

example {base} (c : Invocation base) env events out profile cost (run : specification.costed c env profile events out cost) :
    FramedExecution base env 0 ⟨c.cpu, c.fpcr⟩ events out ∧ cost = profile.traceCost events := run

end ARM64

namespace X86_64
open X86

example : BorrowedState.Equal x25519_invert.requirements := x25519_invert.equal

example {base} (c : Invocation base) :
    (inputRegion c.cpu).base = c.cpu.regs.get .rdi ∧ (resultRegion c.cpu).base = c.cpu.regs.get .rsi ∧
    (inputRegion c.cpu).Disjoint (resultRegion c.cpu) ∧ (fullStack c.cpu).bytes = 200 :=
  ⟨rfl, rfl, c.regions.inputResultApart, rfl⟩

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    ofLE (outputWords c.cpu out).bytes = representative (inputWords c.cpu).bytes ∧
    Crypto.X25519.Mul.Standard.fieldValue (outputWords c.cpu out).bytes = reference (inputWords c.cpu).bytes ∧
    (∀ p, (callScope base c.cpu).protected p → ¬(fullStack c.cpu).Contains p →
      ¬(resultRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.success, r.pc, r.stack, r.live, r.saved, r.platform, r.value, r.fieldValue, r.outside⟩

example {base} (c : Invocation base) env events out weight cost (run : specification.costed c env weight events out cost) :
    LinkedSchedule base c.authority env 0 c.cpu events out ∧ cost = (events.map weight).sum := run

end X86_64

namespace RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)

example : BorrowedState.Equal x25519_invert.requirements := x25519_invert.equal

example {base} (c : Invocation base) :
    (inputRegion c.cpu).base = c.cpu.reg 10#5 ∧ (resultRegion c.cpu).base = c.cpu.reg 11#5 ∧
    (inputRegion c.cpu).Disjoint (resultRegion c.cpu) ∧ (fullStack c.cpu).bytes = 240 ∧
    c.cpu.mem.read16 (base + 176#64) = 0x7139#16 ∧
    c.cpu.mem.read16 (Routine.multiply.address base + 660#64) = 0x0013#16 :=
  ⟨rfl, rfl, c.regions.inputOutputSeparate, rfl, c.invertSuffix, c.multiplySuffix⟩

example {base} (c : Invocation base) (out : CPU) (r : specification.result c out) :
    out.reg 10#5 = 0 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg savedRegs[i.val]! = c.cpu.reg savedRegs[i.val]!) ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
    ofLE (outputWords c.cpu out).bytes = representative (inputWords c.cpu).bytes ∧
    Crypto.X25519.Mul.Standard.fieldValue (outputWords c.cpu out).bytes = reference (inputWords c.cpu).bytes ∧
    (∀ p, (callScope base c.cpu).protected p → ¬(fullStack c.cpu).Contains p →
      ¬(resultRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.success, r.pc, r.stack, r.saved, r.platform _ (.inl rfl), r.platform _ (.inr rfl), r.value, r.fieldValue, r.outside⟩

example {base} (c : Invocation base) (env : c.Environment) events out weight cost
    (run : specification.costed c env weight events out cost) :
    (∃ final, SailRun env.schedule 0 env.machine c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧ cost = (events.map weight).sum := run

end RISCV64
end Crypto.X25519.Invert
