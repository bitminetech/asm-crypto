import Proofs.ChaCha20Block

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open Crypto.Baseline
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (block)

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView)

example : Stateless.Equal chacha20_block.requirements := chacha20_block.equal

example {base} (c : BlockInvocation base) :
    blockKeyRegion c.cpu = ⟨c.cpu.regs.get .rdi, 32⟩ ∧
    blockCounterRegion c.cpu = ⟨c.cpu.regs.get .rsi, 4⟩ ∧
    blockNonceRegion c.cpu = ⟨c.cpu.regs.get .rdx, 12⟩ ∧
    blockOutputRegion c.cpu = ⟨c.cpu.regs.get .rcx, 64⟩ ∧
    blockLinkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ ∧
    blockLiteralRegion base = ⟨base + 0x480#64, 16⟩ ∧
    blockSpecification.stepBound c = 590 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by change blockPath.length = 590; decide +kernel⟩

example {base} (c : BlockInvocation base) (env : c.Environment) events (out : Cpu)
    (run : blockSpecification.scheduled c env events out) (r : blockSpecification.result c out) :
    ScheduledBlockExecution base c.borrowedAuthority env 0 c.cpu events out ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rax = 0#64 :=
  ⟨run, r.returns, r.status⟩

example {base} (c : BlockInvocation base) (out : Cpu) (r : blockSpecification.result c out) :
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    Crypto.ChaCha20.X86_64.blockPlatform out = Crypto.ChaCha20.X86_64.blockPlatform c.cpu ∧
    (∀ reg, savedVector reg = true → out.getXmm reg = c.cpu.getXmm reg) ∧
    readBytes (byteView out.mem) (c.cpu.regs.get .rcx) 64 =
      block (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rdi) 32)
        (UInt32.ofBitVec ((byteView c.cpu.mem).read32 (c.cpu.regs.get .rsi)))
        (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rdx) 12) ∧
    (∀ p, (blockScope base c.cpu).protected p → ¬(blockOutputRegion c.cpu).Contains p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.status, r.returns, r.stack, r.platform, r.vectors, r.output, r.outside⟩

end Crypto.ChaCha20.X86_64

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

example : Stateless.Equal chacha20_block.requirements := chacha20_block.equal

example {base} (c : BlockInvocation base) :
    blockKeyRegion c.cpu = ⟨c.cpu.readReg64 .x0, 32⟩ ∧
    blockCounterRegion c.cpu = ⟨c.cpu.readReg64 .x1, 4⟩ ∧
    blockNonceRegion c.cpu = ⟨c.cpu.readReg64 .x2, 12⟩ ∧
    blockOutputRegion c.cpu = ⟨c.cpu.readReg64 .x3, 64⟩ ∧
    blockFrameRegion c.cpu = ⟨c.cpu.sp - 32#64, 32⟩ ∧ blockSpecification.stepBound c = 1052 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : BlockInvocation base) (env : c.Environment) events out
    (run : blockSpecification.scheduled c env events out) :
    FramedBlockSchedule base env blockFramedStep (blockFramedAmbient env) 0 ⟨c.cpu, c.fpcr⟩ events out :=
  run.2

example {base} (c : BlockInvocation base) out (r : blockSpecification.result c out) :
    out.cpu.readReg64 .x0 = 0#64 ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.sp = c.cpu.sp ∧
    out.cpu.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.cpu.vregs = c.cpu.vregs ∧ out.fpcr = c.fpcr ∧
    readBytes out.cpu.mem (c.cpu.readReg64 .x3) 64 =
      block (readBytes c.cpu.mem (c.cpu.readReg64 .x0) 32)
        (UInt32.ofBitVec (c.cpu.mem.read32 (c.cpu.readReg64 .x1)))
        (readBytes c.cpu.mem (c.cpu.readReg64 .x2) 12) ∧
    (∀ p, (blockScope base c.cpu).protected p → ¬(blockFrameRegion c.cpu).Contains p →
      ¬(blockOutputRegion c.cpu).Contains p → out.cpu.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.1.status, r.1.returns, r.1.abi.stack, r.1.abi.x18_to_x30 ⟨18, by decide⟩ (by decide),
   r.1.abi.vectors, r.2, r.1.output, r.1.outside⟩

end Crypto.ChaCha20.ARM64

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine OpSchedule StateAgrees SystemRegistersAgree chachaInstruction)
open chacha20_block (SailEnvironment sailTransfer)

example : Stateless.Equal chacha20_block.requirements := chacha20_block.equal

example {base} (c : BlockInvocation base) :
    blockKeyRegion c.cpu = ⟨c.cpu.reg 10#5, 32⟩ ∧
    blockCounterRegion c.cpu = ⟨c.cpu.reg 11#5, 4⟩ ∧
    blockNonceRegion c.cpu = ⟨c.cpu.reg 12#5, 12⟩ ∧
    blockOutputRegion c.cpu = ⟨c.cpu.reg 13#5, 64⟩ ∧
    blockFrameRegion c.cpu = ⟨c.cpu.reg 2#5 - 96#64, 96⟩ ∧
    blockImageRegion base = ⟨base, Crypto.Keccak256.byteLength blockInstructions + 2⟩ ∧
    sailTransfer.specification.stepBound c = 1721 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : BlockInvocation base) (out : CPU × Machine) (r : sailTransfer.specification.result c out) :
    out.1.reg 10#5 = 0#64 ∧ out.1.pc = c.cpu.reg 1#5 ∧ out.1.reg 2#5 = c.cpu.reg 2#5 ∧
    out.1.reg 3#5 = c.cpu.reg 3#5 ∧ out.1.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ i < 12, out.1.reg (stackWord i) = c.cpu.reg (stackWord i)) ∧
    readBytes out.1.mem (c.cpu.reg 13#5) 64 =
      block (readBytes c.cpu.mem (c.cpu.reg 10#5) 32)
        (UInt32.ofBitVec (c.cpu.mem.read32 (c.cpu.reg 11#5))) (readBytes c.cpu.mem (c.cpu.reg 12#5) 12) ∧
    (∀ p, (blockScope base c.cpu).protected p → ¬(blockFrameRegion c.cpu).Contains p →
      ¬(blockOutputRegion c.cpu).Contains p → out.1.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.returns, r.stack, r.globalPointer, r.threadPointer, r.saved, r.output, r.outside⟩

example {base} (c : BlockInvocation base) (env : SailEnvironment c) events (out : CPU × Machine)
    (run : sailTransfer.specification.scheduled c env events out) :
    OpSchedule chachaInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      c.cpu events out.2 out.1 ∧ StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 :=
  run.2

end Crypto.ChaCha20.RISCV64
