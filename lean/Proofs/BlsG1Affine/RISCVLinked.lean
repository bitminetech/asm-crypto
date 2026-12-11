import Proofs.BlsFpPow.RISCVCopyValue
import Proofs.BlsG1Affine.RISCVFragments
import Proofs.BlsG1Affine.Layout
import Proofs.BlsFpMul.RISCVStandardSail
import Proofs.BlsFpInverse.RISCVStandardEqual

namespace Crypto.BlsG1Affine.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage Loaded)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

def stackBytes : Nat := 1376

def frame (s : CPU) : Region := ⟨s.reg 2 - 1376#64, stackBytes⟩

def layout (s : CPU) : Layout :=
  ⟨s.reg 10, s.reg 2 - 256#64, s.reg 11, ⟨(frame s).base, 1120⟩⟩

def inputArea (s : CPU) : Region := (layout s).region .input
def outputArea (s : CPU) : Region := (layout s).region .output

def read (l : Layout) (m : Crypto.RISCV64.Memory) (op : Operand) : Nat :=
  (readLimbs m (op.address l)).value

def anchor (s : CPU) (delta : Int) : CPU := {s with pc := s.pc + BitVec.ofInt 64 delta}

def inverseAt (base : Addr) : Addr := base + BitVec.ofInt 64 riscvInverseDelta

def inverseBase (s : CPU) : Addr := s.pc + BitVec.ofInt 64 riscvInverseDelta

def multiplyBase (s : CPU) : Addr := s.pc + BitVec.ofInt 64 riscvMultiplyDelta

theorem multiply_location (s : CPU) :
    multiplyBase s = Crypto.BlsFpInverse.RISCV64.Standard.productAt (inverseBase s) := by
  unfold multiplyBase inverseBase Crypto.BlsFpInverse.RISCV64.Standard.productAt
    Crypto.BlsFpInverse.RISCV64.Standard.powAt Crypto.BlsFpPow.RISCV64.Standard.calleeBase
  simp only [BitVec.add_assoc]
  have delta : BitVec.ofInt 64 riscvMultiplyDelta = BitVec.ofInt 64 riscvInverseDelta +
      (BitVec.ofInt 64 Crypto.BlsFpInverse.Standard.riscvPowDelta + BitVec.ofInt 64 Crypto.BlsFpPow.Standard.riscvMulDelta) := by
    decide +kernel
  rw [delta]

inductive Image where
  | wrapper | multiply | inverse | power

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .multiply => Crypto.BlsFpMul.Standard.riscvInstructions
  | .inverse => Crypto.BlsFpInverse.Standard.riscvInstructions
  | .power => Crypto.BlsFpPow.Standard.riscvInstructions

def Image.address (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .multiply => multiplyBase s
  | .inverse => inverseBase s
  | .power => Crypto.BlsFpInverse.RISCV64.Standard.powAt (inverseBase s)

def Image.region (s : CPU) (image : Image) : Region :=
  ⟨image.address s, byteLength image.bytes + 2⟩

structure Mapped (origin now : CPU) : Prop where
  code : ∀ image : Image, Loaded image.bytes (image.address origin) now.mem
  exec : ∀ image : Image, now.mem.canExec (image.address origin) (byteLength image.bytes + 2) = true
  aligned : ∀ image : Image, (image.address origin).toNat % 2 = 0

end Crypto.BlsG1Affine.RISCV64
