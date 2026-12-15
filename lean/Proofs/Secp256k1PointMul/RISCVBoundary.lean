import Proofs.Secp256k1PointMul.RISCVBlocks
import Proofs.Secp256k1PointAdd.RISCVCopy

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Secp256k1.PointAdd.RISCV64 (CopyLayout copies)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

abbrev liftPoly (ops : List Crypto.Poly1305.RISCV64.Op) : List Op :=
  ops.map (fun op => .core (.core op))

theorem execute_liftPoly (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    execute (liftPoly ops) s = Crypto.Poly1305.RISCV64.execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    change execute (liftPoly ops) (op.step s) = Crypto.Poly1305.RISCV64.execute ops (op.step s)
    exact ih _

def saveCode : List Op := liftPoly (Crypto.Poly1305.RISCV64.callerEnter 288)
def restoreCode : List Op := liftPoly (Crypto.Poly1305.RISCV64.callerLeave 288)
def enterPointers : List Op :=
  [scalar (.add 9 0 12) 2, scalar (.add 18 0 11) 2,
   scalar (.auipc 27 4096) 4, scalar (.addi 27 27 (-648#64)) 4]

def copyInputLayout : CopyLayout := ⟨10, 2, 0, 192, 4, 2, by decide, by decide⟩
def copyOneLayout : CopyLayout := ⟨27, 2, 40, 32, 4, 2, by decide, by decide⟩
def copyOutputLayout : CopyLayout := ⟨2, 9, 0, 0, 2, 4, by decide, by decide⟩

def copyInput : List Op := liftPoly (copies copyInputLayout 12)
def copyOne : List Op := liftPoly (copies copyOneLayout 4)
def copyOutput : List Op := liftPoly (copies copyOutputLayout 12)

def zeroCoordinate (start : Nat) : List Op :=
  (List.range 4).map fun j => scalar (.store .double 0 2 (BitVec.ofNat 64 (start + 8*j))) 2

def seedIndex : List Op := [scalar (.addi 19 0 255) 4]

theorem native_entry_exit :
    enter = saveCode ++ enterPointers ++ copyInput ++ zeroCoordinate 0 ++ copyOne ++ zeroCoordinate 64 ++ seedIndex ∧
    leave.take (copyOutput.length + restoreCode.length) = copyOutput ++ restoreCode := by
  decide +kernel

theorem boundary_checked (base : Addr) :
    checkFragment (imagesAt base) .main 0 saveCode = true ∧
    checkFragment (imagesAt base) .main 28 enterPointers = true ∧
    checkFragment (imagesAt base) .main 40 copyInput = true ∧
    checkFragment (imagesAt base) .main 112 (zeroCoordinate 0) = true ∧
    checkFragment (imagesAt base) .main 120 copyOne = true ∧
    checkFragment (imagesAt base) .main 144 (zeroCoordinate 64) = true ∧
    checkFragment (imagesAt base) .main 152 seedIndex = true ∧
    checkFragment (imagesAt base) .main 242 copyOutput = true ∧
    checkFragment (imagesAt base) .main 314 restoreCode = true := by
  change checkFragment (imagesAt 0) .main 0 saveCode = true ∧
    checkFragment (imagesAt 0) .main 28 enterPointers = true ∧
    checkFragment (imagesAt 0) .main 40 copyInput = true ∧
    checkFragment (imagesAt 0) .main 112 (zeroCoordinate 0) = true ∧
    checkFragment (imagesAt 0) .main 120 copyOne = true ∧
    checkFragment (imagesAt 0) .main 144 (zeroCoordinate 64) = true ∧
    checkFragment (imagesAt 0) .main 152 seedIndex = true ∧
    checkFragment (imagesAt 0) .main 242 copyOutput = true ∧
    checkFragment (imagesAt 0) .main 314 restoreCode = true
  decide +kernel

theorem enter_pointers (s : CPU) :
    let t := execute enterPointers s
    t.reg 9#5 = s.reg 12#5 ∧ t.reg 18#5 = s.reg 11#5 ∧ t.reg 27#5 = s.pc + 0xd7c#64 ∧
      t.reg 2#5 = s.reg 2#5 ∧ t.reg 10#5 = s.reg 10#5 ∧ t.mem = s.mem ∧ t.pc = s.pc + 12#64 := by
  simp (config := {decide := true}) [enterPointers, execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

end Crypto.Secp256k1.PointMul.RISCV64
