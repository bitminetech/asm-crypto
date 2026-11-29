import Proofs.Keccak256.RISCV64RoundExecution

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Crypto.HMACSHA256.ARM64 (writeWords)

def afterBlock : List Op :=
  [.core (.scalar ⟨.load .double 5#5 2#5 416#64, 2⟩),
   .core (.scalar ⟨.addi 28#5 0#5 136#64, 4⟩),
   .core (.scalar ⟨.branch .eq 5#5 0#5 0xfffffffffffffaf2#64, 4⟩)]

theorem afterBlock_decoded :
    [0x530, 0x532, 0x536].map decodeAt = afterBlock.map some := by decide +kernel

set_option maxRecDepth 8192 in
theorem afterBlock_effect (base : Addr) (cpu : CPU) (last : Bool)
    (pc : cpu.pc = base + 0x530#64)
    (flag : cpu.mem.read64 (cpu.reg 2#5 + 416#64) = if last then 1#64 else 0#64) :
    let out := runRoundCode afterBlock cpu
    out.pc = base + (if last then 0x53a else 0x28) ∧
    out.reg 2#5 = cpu.reg 2#5 ∧ out.mem = cpu.mem := by
  have raw : cpu.mem.read64 (cpu.regs[2] + 416#64) = if last then 1#64 else 0#64 := flag
  cases last
  all_goals
    simp (config := { decide := true }) [runRoundCode, afterBlock, Op.step, HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, pc, BitVec.add_assoc,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, raw]

def returnCode : List Op :=
  [.core (.scalar ⟨.load .double 11#5 2#5 424#64, 2⟩),
   .core (.scalar ⟨.load .double 5#5 2#5 0#64, 2⟩),
   .core (.scalar ⟨.load .double 6#5 2#5 8#64, 2⟩),
   .core (.scalar ⟨.load .double 7#5 2#5 16#64, 2⟩),
   .core (.scalar ⟨.load .double 28#5 2#5 24#64, 2⟩),
   .core (.scalar ⟨.store .double 5#5 11#5 0#64, 4⟩),
   .core (.scalar ⟨.store .double 6#5 11#5 8#64, 4⟩),
   .core (.scalar ⟨.store .double 7#5 11#5 16#64, 4⟩),
   .core (.scalar ⟨.store .double 28#5 11#5 24#64, 4⟩),
   .core (.scalar ⟨.addi 10#5 0#5 0#64, 2⟩),
   .core (.scalar ⟨.addi 2#5 2#5 432#64, 2⟩),
   .core (.scalar ⟨.ret, 2⟩)]

theorem returnCode_decoded :
    [0x53a, 0x53c, 0x53e, 0x540, 0x542, 0x544, 0x548, 0x54c, 0x550, 0x554, 0x556, 0x558].map decodeAt =
      returnCode.map some := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem return_effect (cpu : CPU) :
    let out := runRoundCode returnCode cpu
    let output := cpu.mem.read64 (cpu.reg 2#5 + 424#64)
    out.reg 10#5 = 0#64 ∧ out.reg 2#5 = cpu.reg 2#5 + 432#64 ∧
    out.pc = cpu.reg 1#5 &&& ~~~(1#64) ∧
    out.mem = writeWords cpu.mem output
      (fun i => cpu.mem.read64 (wordAddress (cpu.reg 2#5) i)) 4 := by
  simp (config := { decide := true }) [runRoundCode, returnCode, Op.step, HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, writeWords,
    wordAddress, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.write]

end Crypto.Keccak256.RISCV64
