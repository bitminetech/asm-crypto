import Proofs.ChaCha20Xor

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open Crypto.Baseline
open Crypto.ChaCha20 (readBytes buffer)
open EthLib.Cryptography.ChaCha20Poly1305 (crypt)

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView)

example : Stateless.Equal chacha20_xor.requirements := chacha20_xor.equal

example {base} (c : XorBufferCall base) :
    c.cpu.rip = Crypto.ChaCha20.atByte base xorOffset ∧
    xorCounterRegion c.cpu = ⟨c.cpu.regs.get .rdx, 4⟩ ∧
    xorCountRegion c.cpu = ⟨c.cpu.regs.get .r8, 8⟩ ∧
    xorFrameRegion (xorBufferState c.cpu) = ⟨c.cpu.regs.get .rsp - 128#64, 128⟩ ∧
    xorBufferSpecification.stepBound c =
      28 + (blockPath.length + 399) * ((streamLength (streamSetup (xorBufferState c.cpu)) + 63) / 64) :=
  ⟨c.pc, rfl, rfl, rfl, rfl⟩

example {base} (c : XorBufferCall base) (env : c.Environment) events (out : Cpu)
    (run : xorBufferSpecification.scheduled c env events out) (r : xorBufferSpecification.result c out) :
    ScheduledLinkedExecution base c.authority env 0 c.cpu events out ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.regs.get .rax = 0#64 ∧ blockPlatform out = blockPlatform c.cpu ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    (∀ reg, savedVector reg = true → out.getXmm reg = c.cpu.getXmm reg) ∧
    crypt (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rdi) 32)
      (UInt32.ofBitVec ((c.cpu.mem.readSize .d (c.cpu.regs.get .rdx)).setWidth 32))
      (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rsi) 12)
      (buffer (byteView c.cpu.mem) (c.cpu.regs.get .rcx) (c.cpu.mem.readSize .q (c.cpu.regs.get .r8)).toNat) =
    .ok (buffer (byteView out.mem) (c.cpu.regs.get .r9) (c.cpu.mem.readSize .q (c.cpu.regs.get .r8)).toNat) :=
  ⟨run, r.returns, r.stack, r.status, r.platform, r.saves, r.vectors, r.output⟩

example {base} (c : XorBufferCall base) (p : Val)
    (frame : ¬(xorFrameRegion (xorBufferState c.cpu)).Contains p)
    (output : ¬(xorOutputRegion (xorBufferState c.cpu)).Contains p) :
    (xorWholeRun c.cpu).mem.read p = c.cpu.mem.read p :=
  xor_buffer_serial_frame c p frame output

example {base} (c : XorBufferCall base) :
    (streamCounter (streamSetup (xorBufferState c.cpu))).toNat +
      (streamLength (streamSetup (xorBufferState c.cpu)) + 63) / 64 ≤ 2 ^ 32 :=
  c.body.entry.counter

end Crypto.ChaCha20.X86_64

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

example : Stateless.Equal chacha20_xor.requirements := chacha20_xor.equal

example : xorLinkedSetup.take 2 =
    [.stp .W64 .x29 .lr (.PreIndex .sp (-96#64)), .addSubImm .W64 .ADD .x29 .sp 0#12 false] := rfl

example {base} (c : XorBufferCall base) :
    c.cpu.pc = Crypto.ChaCha20.atByte base xorOffset ∧
    xorCounterRegion c.cpu = ⟨c.cpu.readReg64 .x2, 4⟩ ∧ xorCountRegion c.cpu = ⟨c.cpu.readReg64 .x4, 8⟩ ∧
    xorFrameRegion (xorBufferState c.cpu) = ⟨c.cpu.sp - 208#64, 208⟩ ∧
    xorBufferSpecification.stepBound c = 28 + 1515 * (((c.cpu.mem.read64 (c.cpu.readReg64 .x4)).toNat + 63) / 64) :=
  ⟨c.pc, rfl, rfl, rfl, rfl⟩

example {base} (c : XorBufferCall base) (env : c.Environment) events out
    (run : xorBufferSpecification.scheduled c env events out) (r : xorBufferSpecification.result c out) :
    ScheduledExecution base env 0 c.cpu events out.cpu ∧
    FramedBlockSchedule base env blockFramedStep (blockFramedAmbient env) 0 ⟨c.cpu, c.fpcr⟩ events out ∧
    out.cpu.readReg64 .x0 = 0#64 ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.sp = c.cpu.sp ∧
    out.cpu.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.cpu.vregs = c.cpu.vregs ∧ out.fpcr = c.fpcr ∧
    crypt (readBytes c.cpu.mem (c.cpu.readReg64 .x0) 32)
      (UInt32.ofBitVec (c.cpu.mem.read32 (c.cpu.readReg64 .x2)))
      (readBytes c.cpu.mem (c.cpu.readReg64 .x1) 12)
      (memoryBuffer c.cpu.mem (c.cpu.readReg64 .x3) (c.cpu.mem.read64 (c.cpu.readReg64 .x4)).toNat) =
    .ok (memoryBuffer out.cpu.mem (c.cpu.readReg64 .x5) (c.cpu.mem.read64 (c.cpu.readReg64 .x4)).toNat) :=
  ⟨run.1, run.2, r.1.status, r.1.returns, r.1.stackAndRegisters.stack,
    r.1.stackAndRegisters.x18_to_x30 ⟨18, by decide⟩ (by decide), r.1.stackAndRegisters.vectors, r.2, r.1.output⟩

example {base} (c : XorBufferCall base) (p : Address)
    (frame : ¬(xorFrameRegion (xorBufferState c.cpu)).Contains p)
    (output : ¬(xorOutputRegion (xorBufferState c.cpu)).Contains p) :
    (xorWholeRun c.cpu).mem.cells p = c.cpu.mem.cells p :=
  xor_buffer_serial_frame c p frame output

example {base} (c : XorBufferCall base) :
    (streamCounter (streamSetup (xorBufferState c.cpu))).toNat +
      (remainingBytes (streamSetup (xorBufferState c.cpu)) + 63) / 64 ≤ 2 ^ 32 :=
  c.body.entry.counterBound

end Crypto.ChaCha20.ARM64

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine OpSchedule StateAgrees SystemRegistersAgree chachaInstruction)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open chacha20_xor (SailEnvironment sailTransfer)

example : Stateless.Equal chacha20_xor.requirements := chacha20_xor.equal

example {base} (c : XorBufferCall base) :
    c.cpu.pc = Crypto.ChaCha20.atByte base xorOffset ∧
    xorCounterRegion c.cpu = ⟨c.cpu.reg 12#5, 4⟩ ∧ xorCountRegion c.cpu = ⟨c.cpu.reg 14#5, 8⟩ ∧
    xorFrameRegion (xorBufferState c.cpu) = ⟨c.cpu.reg 2#5 - 272#64, 272⟩ ∧
    xorFetchRegion base = ⟨Crypto.ChaCha20.atByte base xorOffset, xorSize + 2⟩ ∧
    sailTransfer.specification.stepBound c = 45 + 1901 * (((c.cpu.mem.read64 (c.cpu.reg 14#5)).toNat + 63) / 64) :=
  ⟨c.pc, rfl, rfl, by simp (config := {decide := true}) [xorFrameRegion, xorBufferState,
    Crypto.HMACSHA256.RISCV64.setPC, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put], rfl, rfl⟩

example {base} (c : XorBufferCall base) (env : SailEnvironment c) events (out : CPU × Machine)
    (run : sailTransfer.specification.scheduled c env events out) (r : sailTransfer.specification.result c out) :
    ScheduledLinkedExecution base env.legacy.schedule 0 c.cpu (xorWholePath c.cpu) events out.1 ∧
    OpSchedule chachaInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      c.cpu events out.2 out.1 ∧ StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 ∧
    out.1.reg 10#5 = 0#64 ∧ out.1.pc = c.cpu.reg 1#5 ∧ out.1.reg 2#5 = c.cpu.reg 2#5 ∧
    out.1.reg 3#5 = c.cpu.reg 3#5 ∧ out.1.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ i : Fin 13, out.1.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    crypt (readBytes c.cpu.mem (c.cpu.reg 10#5) 32)
      (UInt32.ofBitVec (c.cpu.mem.read32 (c.cpu.reg 12#5))) (readBytes c.cpu.mem (c.cpu.reg 11#5) 12)
      (buffer c.cpu.mem (c.cpu.reg 13#5) (c.cpu.mem.read64 (c.cpu.reg 14#5)).toNat) =
    .ok (buffer out.1.mem (c.cpu.reg 15#5) (c.cpu.mem.read64 (c.cpu.reg 14#5)).toNat) :=
  ⟨run.1, run.2.1, run.2.2.1, run.2.2.2, r.status, r.returns, r.stack, r.globalPointer, r.threadPointer, r.saved, r.output⟩

example {base} (c : XorBufferCall base) (p : Crypto.RISCV64.Addr)
    (frame : ¬(xorFrameRegion (xorBufferState c.cpu)).Contains p)
    (output : ¬(xorOutputRegion (xorBufferState c.cpu)).Contains p) :
    (runXor (xorBufferState c.cpu)).mem.cells p = c.cpu.mem.cells p :=
  xor_buffer_serial_frame c p frame output

example {base} (c : XorBufferCall base) :
    (streamCounter (streamSetup (xorBufferState c.cpu))).toNat +
      (remainingBytes (streamSetup (xorBufferState c.cpu)) + 63) / 64 ≤ 2 ^ 32 :=
  c.entry.counterBound

end Crypto.ChaCha20.RISCV64
