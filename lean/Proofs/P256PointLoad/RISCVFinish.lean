import Proofs.P256PointLoad.RISCVRange
import Proofs.P256PointLoad.ARMFinish

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.ARM64 (differenceMask mask_zero)

set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

def scanWord (reg : Reg) (offset : Addr) : Op := scalar (.load .double reg 2 offset) 2
def xorCoordinate (reg : Reg) (offset : Addr) : List Op :=
  [scanWord 5 offset, scalar (.xor reg reg 5) 4]

def compareOutput : List Op :=
  [scanWord 14 96, scanWord 15 104, scanWord 16 112, scanWord 17 120] ++
    xorCoordinate 14 0 ++ xorCoordinate 15 8 ++ xorCoordinate 16 16 ++ xorCoordinate 17 24 ++
    [scalar (.or 14 14 15) 2, scalar (.or 16 16 17) 4, scalar (.or 14 14 16) 4, errorStatus]

def compareResult : Op := scalar (.branch .ne 14 0 4) 2
def successStatus : Op := scalar (.addi 10 0 0) 2

theorem finish_decoded :
    (PointLoadImage.RISCV64.instructions.drop 298 |>.take 16).mapM Crypto.Poly1305.RISCV64.decodeChunk =
      some compareOutput ∧ atOffset 0x3f0 = some compareResult ∧ atOffset 0x3f2 = some successStatus := by
  decide +kernel

def slotWords (s : CPU) (offset : Addr) : Words :=
  let p := s.reg 2 + offset
  ⟨s.mem.read64 p, s.mem.read64 (p + 8#64), s.mem.read64 (p + 16#64), s.mem.read64 (p + 24#64)⟩

structure OutputScan (s t : CPU) : Prop where
  mask : t.reg 14 = differenceMask (slotWords s 96) (slotWords s 0)
  status : t.reg 10 = 5#64
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 44#64

theorem scan_effect (s : CPU) : OutputScan s (execute compareOutput s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [compareOutput, xorCoordinate, scanWord, errorStatus, execute,
    scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, slotWords, differenceMask, zero,
    BitVec.add_assoc, BitVec.reduceAdd, -BitVec.toNat_or, -BitVec.toNat_xor, -BitVec.toNat_ofNat]

theorem comparison_succeeds (s : CPU) :
    (execute compareOutput s).reg 14 = 0#64 ↔ slotWords s 96 = slotWords s 0 := by
  rw [(scan_effect s).mask, mask_zero]

theorem status_branch (s : CPU) :
    (compareResult.step s).pc = s.pc + (if s.reg 14 = 0#64 then 2#64 else 4#64) ∧
      (compareResult.step s).reg 10 = s.reg 10 ∧ (compareResult.step s).mem = s.mem ∧
      (compareResult.step s).reg 2 = s.reg 2 := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases mask : s.reg 14#5 = 0#64 <;>
    simp [compareResult, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken, zero, mask, CPU.advance] <;> exact ⟨rfl, rfl⟩

theorem success_effect (s : CPU) :
    (successStatus.step s).pc = s.pc + 2#64 ∧ (successStatus.step s).reg 10 = 0#64 ∧
      (successStatus.step s).mem = s.mem ∧ (successStatus.step s).reg 2 = s.reg 2 := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [successStatus, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    zero, CPU.advance, CPU.put, CPU.reg]

end Crypto.P256.PointLoad.RISCV64
