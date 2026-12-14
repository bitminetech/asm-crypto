import Proofs.BlsFp12Inverse.RISCVFragments
import Proofs.BlsFp12Inverse.RISCVSail
import Proofs.BlsFp6MulStandard.RISCVLinked
import Proofs.BlsFp6SubStandard.RISCVLinked
import Proofs.BlsFp6NegStandard.RISCVReplay
import Proofs.BlsFp6MulVStandard.RISCVLinked
import Proofs.BlsFp6Inverse.RISCVNative

namespace Crypto.BlsFp12Inverse.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage Loaded)

def stackBytes : Nat := 2528

def frame (s : CPU) : Region := ⟨s.reg 2 - 2528#64, stackBytes⟩

def layout (s : CPU) : Layout :=
  ⟨fun g => match g with
    | .input => s.reg 10
    | .scratch => s.reg 2 - 688#64
    | .result => s.reg 11,
    ⟨(frame s).base, 1840⟩⟩

def anchor (s : CPU) (delta : Int) : CPU := {s with pc := s.pc + BitVec.ofInt 64 delta}

def inverseBase (s : CPU) : Addr := (anchor s riscvInverseDelta).pc

inductive Image where
  | wrapper
  | multiply (which : BlsFp6MulStandard.RISCV64.Image)
  | subtract (which : BlsFp6SubStandard.RISCV64.ImageId)
  | rotate (which : BlsFp6MulVStandard.RISCV64.Image)
  | negate (which : BlsFp6NegStandard.RISCV64.Image)
  | inverse (which : BlsFp6Inverse.RISCV64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .multiply r => r.bytes
  | .subtract r => r.bytes
  | .rotate r => r.bytes
  | .negate r => r.bytes
  | .inverse r => r.bytes

def rotateAnchor (s : CPU) :=
  anchor (anchor s riscvRotateDelta) BlsFp6MulVStandard.Image.riscvCalleeDelta

def Image.address (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .multiply r => r.address (anchor s riscvMulDelta)
  | .subtract r => r.addr (anchor s riscvSubDelta)
  | .rotate .wrapper => (anchor s riscvRotateDelta).pc
  | .rotate (.child r) => r.addr (rotateAnchor s)
  | .negate r => r.addr (anchor s riscvNegDelta)
  | .inverse r => r.address (anchor s riscvInverseDelta)

def Image.region (s : CPU) (image : Image) : Region :=
  ⟨image.address s, byteLength image.bytes + 2⟩

theorem Image.verified {image : Image} (ordinary : ∀ r, image ≠ .inverse r) :
    CheckedSailImage image.bytes := by
  cases image with
  | wrapper => exact wrapper_sail
  | multiply r => exact BlsFp6MulStandard.RISCV64.Image.verified
  | subtract r => exact r.verified
  | rotate r => exact r.verified
  | negate r => exact r.verified
  | inverse r => exact False.elim (ordinary r rfl)

def fetchImage (rotate : Bool) : Image := if rotate then .rotate .wrapper else .wrapper

def fetchSuffix (rotate : Bool) :=
  if rotate then BlsFp6MulVStandard.Image.riscvReturnFetchSuffix else riscvReturnFetchSuffix

structure Mapped (origin now : CPU) : Prop where
  code : ∀ image : Image, Loaded image.bytes (image.address origin) now.mem
  exec : ∀ image : Image, now.mem.canExec (image.address origin) (byteLength image.bytes + 2) = true
  aligned : ∀ image : Image, (image.address origin).toNat % 2 = 0
  suffix : ∀ rotate j, (fits : j < (fetchSuffix rotate).size) →
    now.mem.read8 ((fetchImage rotate).address origin +
      BitVec.ofNat 64 (byteLength (fetchImage rotate).bytes + j)) = (fetchSuffix rotate)[j].toBitVec

end Crypto.BlsFp12Inverse.RISCV64
