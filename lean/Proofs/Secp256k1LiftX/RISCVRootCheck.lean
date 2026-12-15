import Proofs.Secp256k1LiftX.RISCVPaths
import Proofs.P256PointLoad.RISCVFinish

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.ARM64 (differenceMask mask_zero)


open Crypto.P256.PointLoad.RISCV64 (errorStatus scanWord xorCoordinate slotWords)
open Crypto.Poly1305.RISCV64 (checkFragment)

def compareOutput : List Op :=
  [scanWord 14 96, scanWord 15 104, scanWord 16 112, scanWord 17 120] ++
    xorCoordinate 14 32 ++ xorCoordinate 15 40 ++ xorCoordinate 16 48 ++ xorCoordinate 17 56 ++
    [scalar (.or 14 14 15) 2, scalar (.or 16 16 17) 4, scalar (.or 14 14 16) 4, errorStatus]

def compareResult : Op := scalar (.branch .ne 14 0 118) 2
def successStatus : Op := scalar (.addi 10 0 0) 2

theorem comparison_image : checkFragment frameImage 520 (compareOutput ++ [compareResult]) = true ∧
    checkFragment frameImage 680 [successStatus] = true := by decide +kernel

structure OutputScan (s t : CPU) : Prop where
  mask : t.reg 14 = differenceMask (slotWords s 96) (slotWords s 32)
  status : t.reg 10 = 5#64
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  output : t.reg 9 = s.reg 9
  input : t.reg 18 = s.reg 18
  tag : t.reg 19 = s.reg 19
  pool : t.reg 27 = s.reg 27
  pc : t.pc = s.pc + 44#64

theorem scan_effect (s : CPU) : OutputScan s (execute compareOutput s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [compareOutput, xorCoordinate, scanWord, errorStatus, execute,
    scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, slotWords, differenceMask, zero,
    BitVec.add_assoc, BitVec.reduceAdd, -BitVec.toNat_or, -BitVec.toNat_xor, -BitVec.toNat_ofNat]

theorem comparison_succeeds (s : CPU) :
    (execute compareOutput s).reg 14 = 0#64 ↔ slotWords s 96 = slotWords s 32 := by
  rw [(scan_effect s).mask, mask_zero]

theorem status_branch (s : CPU) :
    (compareResult.step s).pc = s.pc + (if s.reg 14 = 0#64 then 2#64 else 118#64) ∧
      (compareResult.step s).reg 10 = s.reg 10 ∧ (compareResult.step s).mem = s.mem ∧
      (compareResult.step s).reg 2 = s.reg 2 := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases mask : s.reg 14#5 = 0#64 <;>
    simp [compareResult, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken, zero, mask, CPU.advance] <;> exact ⟨rfl, rfl⟩

end Crypto.Secp256k1.LiftX.RISCV64
