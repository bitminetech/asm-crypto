import Proofs.SHA512Block.RISCV64SeedUpdate

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512SeedImage.RISCV64 (update)

structure EmptyUpdateEntry (s out : CPU) (count : BitVec 64) : Prop where
  bytes : out.reg 18#5 = count
  context : out.reg 8#5 = s.reg 10#5
  source : out.reg 9#5 = seedUpdateInput s
  stack : out.reg 2#5 = s.reg 2#5
  cursor : out.pc = s.pc + 98#64
  memory : out.mem = s.mem.write64 (s.reg 10#5 + 64#64) count

/-- The one-shot wrapper initializes the streaming byte counter before
entering update. Thus the partial-buffer branch is never needed here. -/
theorem emptyUpdate_effect (s : CPU) (count : BitVec 64)
    (prior : s.mem.read64 (s.reg 10#5 + 64#64) = 0#64)
    (requested : s.mem.read64 (s.reg 11#5 + 16#64) = count) :
    EmptyUpdateEntry s (seedUpdateBeforeBlocks s) count := by
  have lengthRaw : s.mem.read64 (s.regs[11] + 16#64) = count := by simpa [CPU.reg] using requested
  have emptyRaw : s.mem.read64 (s.regs[10] + 64#64) = 0#64 := by simpa [CPU.reg] using prior
  constructor <;> simp (config := {decide := true}) [seedUpdateBeforeBlocks, seedUpdateInitial, seedUpdateInput,
    execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Branch.taken, CPU.put, CPU.advance, CPU.write, CPU.reg,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, lengthRaw, emptyRaw, BitVec.add_assoc]

structure FullBlockGate (s out : CPU) : Prop where
  count : out.reg 12#5 = s.reg 18#5 >>> 7
  length : out.reg 18#5 = s.reg 18#5
  context : out.reg 8#5 = s.reg 8#5
  source : out.reg 9#5 = s.reg 9#5
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = s.mem
  cursor : out.pc = s.pc + (if s.reg 18#5 >>> 7 = 0#64 then 20#64 else 6#64)

theorem fullBlockGate_effect (s : CPU) :
    FullBlockGate s (execute seedUpdateCheckBlocks s) := by
  by_cases empty : s.regs[18] >>> 7 = 0#64 <;>
    constructor <;> simp (config := {decide := true}) [seedUpdateCheckBlocks, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Branch.taken, CPU.put, CPU.advance, CPU.reg, empty, BitVec.add_assoc]

def updateFullCallImage := (update.drop 46).take 5

def updateFullCall : List Op :=
  [scalar (.add 10 0 8) 2, scalar (.add 11 0 9) 2, scalar (.slli 5 12 7#6) 4, scalar (.add 9 9 5) 2,
    .core (.core (.jal 1#5 386#64))]

theorem updateFullCall_decoded :
    updateFullCallImage.mapM decodeChunk = some updateFullCall := by decide +kernel

structure FullBlockCall (s out : CPU) : Prop where
  context : out.reg 8#5 = s.reg 8#5
  hash : out.reg 10#5 = s.reg 8#5
  input : out.reg 11#5 = s.reg 9#5
  blocks : out.reg 12#5 = s.reg 12#5
  nextSource : out.reg 9#5 = s.reg 9#5 + (s.reg 12#5 <<< 7)
  length : out.reg 18#5 = s.reg 18#5
  stack : out.reg 2#5 = s.reg 2#5
  cursor : out.pc = s.pc + 396#64
  link : out.reg 1#5 = s.pc + 14#64
  memory : out.mem = s.mem

theorem updateFullCall_effect (s : CPU) : FullBlockCall s (execute updateFullCall s) := by
  constructor <;> simp (config := {decide := true}) [updateFullCall, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.put, CPU.advance, CPU.reg, BitVec.add_assoc]

structure TailCopySetup (s out : CPU) : Prop where
  bytes : out.reg 6#5 = s.reg 18#5 &&& 127#64
  destination : out.reg 7#5 = s.reg 8#5 + 72#64
  source : out.reg 9#5 = s.reg 9#5
  stack : out.reg 2#5 = s.reg 2#5
  cursor : out.pc = s.pc + 8#64
  memory : out.mem = s.mem

theorem tailCopySetup_effect (s : CPU) : TailCopySetup s (execute seedUpdateCopySetup s) := by
  constructor <;> simp (config := {decide := true}) [seedUpdateCopySetup, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.put, CPU.advance, CPU.reg, BitVec.add_assoc]

end Crypto.SHA512OneShot.RISCV64
