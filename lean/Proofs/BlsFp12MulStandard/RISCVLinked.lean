import Proofs.BlsFp12MulStandard.RISCVFragments
import Proofs.BlsFp12MulStandard.RISCVSail
import Proofs.BlsFp6MulStandard.RISCVLinked
import Proofs.BlsFp6SubStandard.RISCVLinked
import Proofs.BlsFp6AddStandard.RISCVLinked
import Proofs.BlsFp6MulVStandard.RISCVLinked
import Proofs.BlsFp6Inverse.RISCVNative

namespace Crypto.BlsFp12MulStandard.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage Loaded)

def stackBytes : Nat := 3104

def frame (s : CPU) : Region := ⟨s.reg 2 - 3104#64, stackBytes⟩

def layout (s : CPU) : Layout :=
  ⟨fun g => match g with
    | .input => s.reg 10
    | .scratch => s.reg 2 - 1264#64
    | .other => s.reg 11
    | .sums => s.reg 2 - 1264#64 + 576#64
    | .result => s.reg 12,
    ⟨(frame s).base, 1840⟩⟩

def anchor (s : CPU) (delta : Int) : CPU := {s with pc := s.pc + BitVec.ofInt 64 delta}


inductive Image where
  | wrapper
  | multiply (which : BlsFp6MulStandard.RISCV64.Image)
  | subtract (which : BlsFp6SubStandard.RISCV64.ImageId)
  | add (which : BlsFp6AddStandard.RISCV64.ImageId)
  | rotate (which : BlsFp6MulVStandard.RISCV64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .multiply r => r.bytes
  | .subtract r => r.bytes
  | .add r => r.bytes
  | .rotate r => r.bytes

def rotateAnchor (s : CPU) :=
  anchor (anchor s riscvRotateDelta) BlsFp6MulVStandard.Image.riscvCalleeDelta

def Image.address (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .multiply r => r.address (anchor s riscvMulDelta)
  | .subtract r => r.addr (anchor s riscvSubDelta)
  | .add r => r.addr (anchor s riscvAddDelta)
  | .rotate .wrapper => (anchor s riscvRotateDelta).pc
  | .rotate (.child r) => r.addr (rotateAnchor s)

def Image.region (s : CPU) (image : Image) : Region :=
  ⟨image.address s, byteLength image.bytes + 2⟩

theorem Image.verified {image : Image} :
    CheckedSailImage image.bytes := by
  cases image with
  | wrapper => exact wrapper_sail
  | multiply r => exact BlsFp6MulStandard.RISCV64.Image.verified
  | subtract r => exact r.verified
  | add r => exact r.verified
  | rotate r => exact r.verified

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

end Crypto.BlsFp12MulStandard.RISCV64
