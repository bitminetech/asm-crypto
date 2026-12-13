import Proofs.Poly1305

open Crypto.Baseline
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (poly1305)

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (FramedState)

example : Stateless.Equal poly1305_mac.requirements := poly1305_mac.equal

example {base} (c : MacInvocation base) :
    (macKeyRegion c.cpu).bytes = 32 ∧
    (macHeaderRegion c.cpu).base = c.cpu.readReg64 .x1 + 8#64 ∧
    (macHeaderRegion c.cpu).bytes = 16 ∧ c.message.size ≤ c.messageCapacity ∧
    (macPayloadRegion c.cpu c.message).bytes = c.message.bytes.size ∧
    (macTagRegion c.cpu).base = c.cpu.readReg64 .x2 ∧ (macTagRegion c.cpu).bytes = 16 ∧
    (macStackRegion c.cpu).bytes = 208 ∧
    macSpecification.stepBound c = 1626 + 90 * macFullLength c.message.bytes.size :=
  ⟨rfl, rfl, rfl, c.messageFits, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : MacInvocation base) :
    readBytes c.cpu.mem (c.cpu.readReg64 .x0) 32 = c.key ∧
    c.cpu.mem.read64 (c.cpu.readReg64 .x1) = BitVec.ofNat 64 c.message.size ∧
    c.cpu.mem.read64 (c.cpu.readReg64 .x1 + 8#64) = BitVec.ofNat 64 c.message.offset ∧
    c.cpu.mem.read64 (c.cpu.readReg64 .x1 + 16#64) = BitVec.ofNat 64 c.message.bytes.size ∧
    ∀ i : Fin c.message.bytes.size,
      c.cpu.mem.read8 (c.cpu.readReg64 .x1 + BitVec.ofNat 64 (c.message.offset + i.val)) =
        c.message.bytes[i.val]!.toBitVec :=
  ⟨c.keyBytes, c.encoded.size, c.encoded.offset, c.encoded.count, c.encoded.bytes⟩

example {base} (c : MacInvocation base) (env : c.Environment) events (out : FramedState)
    (run : macSpecification.scheduled c env events out) :
    FramedMacSchedule base env initFramedStep (initFramedAmbient env) 0 ⟨c.cpu, c.fpcr⟩ events out :=
  run.2

example {base scope} {env : BorrowEnvironment scope (fun _ => True)}
    {hardware ambient tick before events out}
    (run : FramedMacSchedule base env hardware ambient tick before events out)
    (scalar : ∀ op s t, LinkedOperation op → hardware op s t → t.fpcr = s.fpcr)
    (restored : ∀ n s, (ambient n s).fpcr = s.fpcr) :
    out.fpcr = before.fpcr :=
  mac_preservesFPCR run scalar restored

example {base} (c : MacInvocation base) (out : FramedState) (r : macSpecification.result c out) :
    out.cpu.readReg64 .x0 = 0#64 ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.sp = c.cpu.sp ∧
    out.cpu.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.cpu.vregs = c.cpu.vregs ∧ out.fpcr = c.fpcr ∧
    readBytes out.cpu.mem (c.cpu.readReg64 .x2) 16 = poly1305 c.key c.message.bytes ∧
    (∀ p, (macScope base c.cpu c.message).protected p → ¬(macStackRegion c.cpu).Contains p →
      ¬(macTagRegion c.cpu).Contains p → out.cpu.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.1.status, r.1.returns, r.1.abi.stack, r.1.abi.x18_to_x30 ⟨18, by decide⟩ (by decide),
    r.1.abi.vectors, r.2, r.1.tag, r.1.unchanged⟩

end Crypto.Poly1305.ARM64

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.X86_64 (byteView platformState savedReg)

example : Stateless.Equal poly1305_mac.requirements := poly1305_mac.equal

example {base} (c : MacInvocation base) :
    (macKeyRegion c.cpu).bytes = 32 ∧
    (macHeaderRegion c.cpu).base = c.cpu.regs.get .rsi + 8#64 ∧
    (macHeaderRegion c.cpu).bytes = 16 ∧ c.message.size ≤ c.messageCapacity ∧
    (macPayloadRegion c.cpu c.message).bytes = c.message.bytes.size ∧
    (macTagRegion c.cpu).base = c.cpu.regs.get .rdx ∧ (macTagRegion c.cpu).bytes = 16 ∧
    (macStackRegion c.cpu).bytes = 232 ∧ (macLinkRegion c.cpu).bytes = 8 ∧
    macSpecification.stepBound c = 2784 + 160 * macFullLength c.message.bytes.size :=
  ⟨rfl, rfl, rfl, c.messageFits, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : MacInvocation base) :
    readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rdi) 32 = c.key ∧
    (byteView c.cpu.mem).read64 (c.cpu.regs.get .rsi) = BitVec.ofNat 64 c.message.size ∧
    (byteView c.cpu.mem).read64 (c.cpu.regs.get .rsi + 8#64) = BitVec.ofNat 64 c.message.offset ∧
    (byteView c.cpu.mem).read64 (c.cpu.regs.get .rsi + 16#64) = BitVec.ofNat 64 c.message.bytes.size ∧
    ∀ i : Fin c.message.bytes.size,
      (byteView c.cpu.mem).read8 (c.cpu.regs.get .rsi + BitVec.ofNat 64 (c.message.offset + i.val)) =
        c.message.bytes[i.val]!.toBitVec :=
  ⟨c.keyEncoding, c.encoded.size, c.encoded.offset, c.encoded.count, c.encoded.bytes⟩

example {base} (c : MacInvocation base) (out : Cpu) (r : macSpecification.result c out) :
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    readBytes (byteView out.mem) (c.cpu.regs.get .rdx) 16 = poly1305 c.key c.message.bytes ∧
    (∀ p, (macScope base c.cpu c.message).protected p → ¬(macStackRegion c.cpu).Contains p →
      ¬(macTagRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.status, r.returns, r.stack, r.saved, r.platform, r.tag, r.frame⟩

end Crypto.Poly1305.X86_64

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine OpSchedule StateAgrees SystemRegistersAgree polyInstruction)
open poly1305_mac (SailEnvironment sailTransfer)

example : Stateless.Equal poly1305_mac.requirements := poly1305_mac.equal

example {base} (c : MacInvocation base) :
    (macKeyRegion c.cpu).bytes = 32 ∧
    (macHeaderRegion c.cpu).base = c.cpu.reg 11#5 + 8#64 ∧
    (macHeaderRegion c.cpu).bytes = 16 ∧ c.message.size ≤ c.messageCapacity ∧
    (macPayloadRegion c.cpu c.message).bytes = c.message.bytes.size ∧
    (macTagRegion c.cpu).base = c.cpu.reg 12#5 ∧ (macTagRegion c.cpu).bytes = 16 ∧
    (macStackRegion c.cpu).bytes = 240 ∧
    sailTransfer.specification.stepBound c = 2877 + 160 * macFullLength c.message.bytes.size :=
  ⟨rfl, rfl, rfl, c.messageFits, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : MacInvocation base) :
    readBytes c.cpu.mem (c.cpu.reg 10#5) 32 = c.key ∧
    c.cpu.mem.read64 (c.cpu.reg 11#5) = BitVec.ofNat 64 c.message.size ∧
    c.cpu.mem.read64 (c.cpu.reg 11#5 + 8#64) = BitVec.ofNat 64 c.message.offset ∧
    c.cpu.mem.read64 (c.cpu.reg 11#5 + 16#64) = BitVec.ofNat 64 c.message.bytes.size ∧
    ∀ i : Fin c.message.bytes.size,
      c.cpu.mem.read8 (c.cpu.reg 11#5 + BitVec.ofNat 64 (c.message.offset + i.val)) =
        c.message.bytes[i.val]!.toBitVec :=
  ⟨c.keyEncoding, c.encoded.size, c.encoded.offset, c.encoded.count, c.encoded.bytes⟩

example {base} (c : MacInvocation base) (out : CPU × Machine) (r : sailTransfer.specification.result c out) :
    out.1.reg 10#5 = 0#64 ∧ out.1.pc = c.cpu.reg 1#5 ∧
    out.1.reg 2#5 = c.cpu.reg 2#5 ∧ out.1.reg 3#5 = c.cpu.reg 3#5 ∧ out.1.reg 4#5 = c.cpu.reg 4#5 ∧
    readBytes out.1.mem (c.cpu.reg 12#5) 16 = poly1305 c.key c.message.bytes ∧
    (∀ p, (macScope base c.cpu c.message).protected p → ¬(macStackRegion c.cpu).Contains p →
      ¬(macTagRegion c.cpu).Contains p → out.1.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.returns, r.stack, r.gp, r.tp, r.tag, r.frame⟩

example (base : BitVec 64) (r : CallRoutine) :
    (macLinkedRegion base r).base = routineAddress base r ∧
    (macLinkedRegion base r).bytes = Crypto.Keccak256.byteLength (routineInstructions r) + 2 :=
  ⟨rfl, rfl⟩

example {base} (c : MacInvocation base) (env : SailEnvironment c) events (out : CPU × Machine)
    (run : sailTransfer.specification.scheduled c env events out) :
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      c.cpu events out.2 out.1 ∧ StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 :=
  run.2

end Crypto.Poly1305.RISCV64
