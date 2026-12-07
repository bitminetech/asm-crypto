import Proofs.P256PointLoad.X86Range
import Proofs.P256PointLoad.RISCVRange
import Proofs.P256ModMul.X86ABI
import Proofs.HMACSHA256.X86Setup

namespace Crypto.P256.PointLoad

set_option maxRecDepth 14500
set_option maxHeartbeats 8000000

namespace X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (q_trunc)
open Crypto.P256.ModMul.X86_64 (writeLimbs)

def storeWord (reg : GPR) (offset : Val) (width : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := offset}) (.reg reg), width⟩

def storeCoordinate (offset : Val) (firstWidth : Nat) : List Instr :=
  [storeWord .r8 offset firstWidth, storeWord .r9 (offset + 8#64) 5,
   storeWord .r10 (offset + 16#64) 5, storeWord .r11 (offset + 24#64) 5]

theorem stores_decoded :
    (PointLoadImage.X86_64.instructions.drop 31 |>.take 4).mapM decodeChunk = some (storeCoordinate 0 4) ∧
    (PointLoadImage.X86_64.instructions.drop 53 |>.take 4).mapM decodeChunk = some (storeCoordinate 32 5) := by
  decide +kernel

theorem store_step (s : Cpu) (reg : GPR) (offset : Val) (width : Nat) (live : s.ms = none) :
    step (storeWord reg offset width) s =
      { s with mem := s.mem.writeSize .q (s.regs.get .rsp + offset) (s.regs.get reg),
               rip := s.rip + BitVec.ofNat 64 width } := by
  simp [storeWord, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.getReg, Ea.addr, Ea.offset, q_trunc]

structure StoredCoordinate (offset : Val) (firstWidth : Nat) (s t : Cpu) : Prop where
  memory : t.mem = writeLimbs s.mem (s.regs.get .rsp + offset) (limbs s)
  registers : t.regs = s.regs
  flags : t.flags = s.flags
  pc : t.rip = s.rip + BitVec.ofNat 64 (firstWidth + 15)
  live : t.ms = none

theorem store_coordinate_effect (s : Cpu) (offset : Val) (firstWidth : Nat) (live : s.ms = none) :
    StoredCoordinate offset firstWidth s (execute (storeCoordinate offset firstWidth) s) := by
  constructor <;> simp [storeCoordinate, execute, store_step, live, writeLimbs, limbs, BitVec.add_assoc, BitVec.ofNat_add]

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute scalar decodeChunk)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

def storeWord (reg : Reg) (offset : Addr) : Op := scalar (.store .double reg 2 offset) 2

def storeCoordinate (offset : Addr) : List Op :=
  [storeWord 14 offset, storeWord 15 (offset + 8#64), storeWord 16 (offset + 16#64), storeWord 17 (offset + 24#64)]

theorem stores_decoded :
    (PointLoadImage.RISCV64.instructions.drop 129 |>.take 4).mapM decodeChunk = some (storeCoordinate 0) ∧
    (PointLoadImage.RISCV64.instructions.drop 240 |>.take 4).mapM decodeChunk = some (storeCoordinate 32) := by
  decide +kernel

structure StoredCoordinate (offset : Addr) (s t : CPU) : Prop where
  memory : t.mem = writeLimbs s.mem (s.reg 2 + offset) (comparisonWords s)
  registers : t.regs = s.regs
  pc : t.pc = s.pc + 8#64

theorem store_coordinate_effect (s : CPU) (offset : Addr) :
    StoredCoordinate offset s (execute (storeCoordinate offset) s) := by
  constructor <;> simp [storeCoordinate, storeWord, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, writeLimbs, writeWords, wordAt, comparisonWords, BitVec.add_assoc, CPU.advance, CPU.write, CPU.reg, BitVec.ofNat_eq_ofNat, BitVec.add_zero]

end RISCV64
end Crypto.P256.PointLoad
