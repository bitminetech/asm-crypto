import Proofs.BlsFp12CyclotomicSquareStandard.RISCVFragments
import Proofs.BlsFp12CyclotomicSquareStandard.Layout
import Proofs.BlsFp2MulStandard.RISCVSchedule
import Proofs.BlsFp2AddStandard.RISCVReplay
import Proofs.BlsFp2SubStandard.RISCVReplay
import Proofs.BlsFp2MulNrStandard.RISCVReplay

namespace Crypto.BlsFp12CyclotomicSquareStandard.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage Loaded)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

def stackBytes : Nat := 1840

def frame (s : CPU) : Region := ⟨s.reg 2 - 1840#64, stackBytes⟩

def layout (s : CPU) : Layout :=
  ⟨(fun b => if b then s.reg 10 + 288#64 else s.reg 10), s.reg 2 - 592#64, s.reg 11, ⟨(frame s).base, 1248⟩⟩

def inputArea (s : CPU) (b : Bool) : Region := (layout s).group (.input b)
def outputArea (s : CPU) : Region := (layout s).group .result

def read (l : Layout) (m : Crypto.RISCV64.Memory) (op : Operand) : Crypto.BlsFp6Mul.Pair :=
  let p := op.address l
  ((readLimbs m p).value, (readLimbs m (p + 48#64)).value)

def anchor (s : CPU) (delta : Int) : CPU := {s with pc := s.pc + BitVec.ofInt 64 delta}


inductive Image where
  | wrapper
  | multiply (which : Crypto.BlsFp2MulStandard.RISCV64.Image)
  | add (which : Crypto.BlsFp2AddStandard.RISCV64.ImageId)
  | subtract (which : Crypto.BlsFp2SubStandard.RISCV64.ImageId)
  | nonresidue (which : Crypto.BlsFp2MulNrStandard.RISCV64.ImageId)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .multiply r => r.bytes
  | .add r => r.bytes
  | .subtract r => r.bytes
  | .nonresidue r => r.bytes

def Image.address (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .multiply r => r.addr (anchor s riscvMulDelta)
  | .add r => r.addr (anchor s riscvAddDelta)
  | .subtract r => r.addr (anchor s riscvSubDelta)
  | .nonresidue r => r.addr (anchor s riscvNonresidueDelta)

def Image.region (s : CPU) (image : Image) : Region :=
  ⟨image.address s, byteLength image.bytes + 2⟩

theorem Image.verified {image : Image} :
    CheckedSailImage image.bytes := by
  cases image with
  | wrapper => exact wrapper_sail
  | multiply r => exact r.verified
  | add r => exact r.verified
  | subtract r => exact r.verified
  | nonresidue r => exact r.verified

structure Mapped (origin now : CPU) : Prop where
  code : ∀ image : Image, Loaded image.bytes (image.address origin) now.mem
  exec : ∀ image : Image, now.mem.canExec (image.address origin) (byteLength image.bytes + 2) = true
  aligned : ∀ image : Image, (image.address origin).toNat % 2 = 0

end Crypto.BlsFp12CyclotomicSquareStandard.RISCV64
