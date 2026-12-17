import Proofs.KzgComputeCells.ARMMap
import Proofs.KzgComputeBlobKzgProof.ARMEntry
import Proofs.KzgComputeBlobKzgProof.ARMFragments
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def buffers (s : State) (n : Nat) : Buffers := ⟨s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.readReg64 .x3, n, s.readReg64 .x4⟩
def frame (s : State) := stackRegion (s.sp) 2832
def countAddress (base : Word) := inputAddress base arm64CountDelta
def countArea (base : Word) : Region := ⟨countAddress base,8⟩

def codeRegion (base : Word) : Region := ⟨base,276⟩

def parseRegions (base : Word) (s : State) :=
  Crypto.Kzg.BlobToPoly.ARM64.fixedRegions (parseBase base) (s.writeReg64 .x1 (countAddress base))

theorem parse_fixed (base : Word) (s u : State) (arg : u.readReg64 .x1 = countAddress base) :
    Crypto.Kzg.BlobToPoly.ARM64.fixedRegions (parseBase base) u = parseRegions base s := by
  unfold Crypto.Kzg.BlobToPoly.ARM64.fixedRegions Crypto.Kzg.BlobToPoly.ARM64.countArea
  rw [arg]
  rfl

def Fixed (rom : Region → Prop) (base : Word) (s : State) (r : Region) : Prop :=
  r = codeRegion base ∨ r ∈ parseRegions base s ∨ rom r

def scope (rom : Region → Prop) (base : Word) (s : State) (n : Nat) : BorrowScope :=
  ownership (buffers s n) (frame s) (Fixed rom base s)

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
