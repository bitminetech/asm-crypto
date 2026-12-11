import Proofs.X25519.AllEqual

open Crypto.Baseline
open Crypto.X25519.Add (FieldElement)
open EthLib.Base.ByteOrder (ofLE)

namespace Crypto.X25519.Ladder

example (scalar u : FieldElement) :
    EthLib.Cryptography.X25519.x25519 scalar u =
      EthLib.Base.ByteOrder.toLE 32 (sharedCoordinate scalar u) :=
  Pinned.sharedCoordinate_bytes scalar u

set_option maxHeartbeats 2000000 in
example (scalar u before : FieldElement) :
    referenceResult scalar u before =
      let result := EthLib.Cryptography.X25519.x25519 scalar u
      if ofLE result = 0 then (Status.zero, before) else (Status.ok, result) := by
  by_cases h : ofLE (EthLib.Cryptography.X25519.x25519 scalar u) = 0
  · simp only [referenceResult, Pinned.ethLibReference, h, if_true]
  · simp only [referenceResult, Pinned.ethLibReference, h, if_false]

private def expected (scalar u before : FieldElement) : BitVec 64 × FieldElement :=
  let result := EthLib.Cryptography.X25519.x25519 scalar u
  if ofLE result = 0 then (7, before) else (0, result)

set_option maxHeartbeats 2000000 in
private theorem encode_expected (scalar u before : FieldElement) :
    (BitVec.ofNat 64 (referenceResult scalar u before).1.code,
      (referenceResult scalar u before).2) = expected scalar u before := by
  by_cases h : ofLE (EthLib.Cryptography.X25519.x25519 scalar u) = 0 <;>
    simp only [referenceResult, Pinned.ethLibReference, expected, h, if_true, if_false, Status.code] <;> rfl

example : Status.ok.code = 0 ∧ Status.zero.code = 7 := ⟨rfl, rfl⟩

example : Crypto.Baseline.Stateless.Equal Crypto.X25519.Ladder.ARM64.x25519.requirements :=
  Crypto.X25519.Ladder.ARM64.x25519.equal

example : Crypto.Baseline.Stateless.Equal Crypto.X25519.Ladder.X86_64.x25519.requirements :=
  Crypto.X25519.Ladder.X86_64.x25519.equal

example : Crypto.Baseline.Stateless.Equal Crypto.X25519.Ladder.RISCV64.x25519.requirements :=
  Crypto.X25519.Ladder.RISCV64.x25519.equal

namespace ARM64

open Crypto.ARM64.Imported

example {base} (call : Invocation base) (out : FullState) (r : specification.result call out) :
    ModeledCPUABI call.cpu out.cpu ∧ out.cpu.pc = call.cpu.readReg64 .lr ∧
    out.cpu.status = .Running ∧ out.fpcr = call.fpcr ∧
    (∀ p, (callScope base call.cpu).protected p → ¬(outputRegion call.cpu).Contains p →
      ¬(stackAllocation call.cpu).Contains p → out.cpu.mem.cells p = call.cpu.mem.cells p) :=
  ⟨r.1.abi, r.1.returned, r.1.live, r.2, r.1.outside⟩

example {base} (call : Invocation base) (out : FullState) (r : specification.result call out) :
    (out.cpu.readReg64 .x0, (Crypto.X25519.Add.ARM64.readWords out.cpu.mem (outputRegion call.cpu).base).bytes) =
    expected call.toCaller.scalar call.toCaller.coordinate
      (Crypto.X25519.Add.ARM64.readWords call.cpu.mem (outputRegion call.cpu).base).bytes :=
  r.1.value.trans (encode_expected _ _ _)

example {base} (call : Invocation base) env profile events out cost
    (run : specification.costed call env profile events out cost) :
    FramedExecution base env 0 ⟨call.cpu, call.fpcr⟩ events out ∧ cost = profile.traceCost events := run

end ARM64

namespace X86_64

open X86
open Crypto.X86_64 (savedReg platformState)

example {base} (call : Invocation base) (out : Cpu) (r : specification.result call out) :
    out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64 ∧
    out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState call.cpu ∧
    (∀ p, (scopeOf base call.cpu).protected p → ¬(allocation call.cpu).Contains p →
      ¬(outputRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p) :=
  ⟨r.stack, r.pc, r.live, r.saved, r.platform, r.frame⟩

open Crypto.X25519.Add.X86_64 (memoryWords)

example {base} (call : Invocation base) (out : Cpu) (r : specification.result call out) :
    (out.regs.get .rax, (memoryWords out (call.cpu.regs.get .rdx)).bytes) =
    expected (scalarWords call.cpu).bytes (coordinateWords call.cpu).bytes
      (memoryWords call.cpu (call.cpu.regs.get .rdx)).bytes :=
  r.value.trans (encode_expected _ _ _)

example {base} (call : Invocation base) env weight events out cost
    (run : specification.costed call env weight events out cost) :
    Schedule base call.authority env 0 call.cpu events out ∧ cost = (events.map weight).sum := run

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.X25519.Invert.RISCV64 (instruction Op)

example {base} (call : Invocation base) (out : CPU) (r : specification.result call out) :
    out.pc = call.cpu.reg 1 ∧ out.reg 2 = call.cpu.reg 2 ∧
    (∀ i : Fin 13, out.reg savedRegs[i.val]! = call.cpu.reg savedRegs[i.val]!) ∧
    out.reg 3 = call.cpu.reg 3 ∧ out.reg 4 = call.cpu.reg 4 ∧
    (∀ p, (scopeOf base call.cpu).protected p → ¬(allocation call.cpu).Contains p →
      ¬(outputRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p) :=
  ⟨r.pc, r.sp, r.saved, r.platform _ (.inl rfl), r.platform _ (.inr rfl), r.outside⟩

example {base} (call : Invocation base) (out : CPU) (r : specification.result call out) :
    (out.reg 10, (destinationWords call.cpu out).bytes) =
    expected (scalarWords call.cpu).bytes (coordinateWords call.cpu).bytes
      (destinationWords call.cpu call.cpu).bytes :=
  r.value.trans (encode_expected _ _ _)

example {base} (call : Invocation base) (env : call.Env) weight events out cost
    (run : specification.costed call env weight events out cost) :
    (∃ machine, OpSchedule instruction Op.width Op.step Op.accesses env.schedule 0 env.machine
      call.cpu events machine out ∧ StateAgrees machine out ∧ SystemRegistersAgree env.machine machine) ∧
    cost = (events.map weight).sum := run

end RISCV64

end Crypto.X25519.Ladder
