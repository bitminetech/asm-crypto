import Proofs.KzgComputeCells.ARMMap
import Proofs.KzgComputeCellsAndKzgProofs.ARMEntry
import Proofs.KzgComputeCellsAndKzgProofs.ARMFragments
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
import Proofs.KzgComputeCellsAndKzgProofs.ARMWrapper
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def buffers (s : State) (n : Nat) : Buffers :=
  ⟨s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, n, s.readReg64 .x3, s.readReg64 .x4⟩
def frame (s : State) := stackRegion (s.sp) 2560
def countAddress (base : Word) := inputAddress base arm64CountDelta
def countArea (base : Word) : Region := ⟨countAddress base,8⟩

def codeRegion (base : Word) : Region := ⟨base,192⟩

def parseRegions (base : Word) (s : State) :=
  Crypto.Kzg.BlobToPoly.ARM64.fixedRegions (parseBase base) (s.writeReg64 .x1 (countAddress base))
def coeffRegions (base : Word) (s : State) :=
  Crypto.Kzg.EvalToCoeff.ARM64.fixedRegions (coeffBase base) (s.setPC (coeffBase base))

theorem parse_fixed (base : Word) (s u : State) (arg : u.readReg64 .x1 = countAddress base) :
    Crypto.Kzg.BlobToPoly.ARM64.fixedRegions (parseBase base) u = parseRegions base s := by
  unfold Crypto.Kzg.BlobToPoly.ARM64.fixedRegions Crypto.Kzg.BlobToPoly.ARM64.countArea
  rw [arg]
  rfl

theorem coeff_fixed (base : Word) (s u : State) (pc : u.pc = coeffBase base) :
    Crypto.Kzg.EvalToCoeff.ARM64.fixedRegions (coeffBase base) u = coeffRegions base s := by
  unfold Crypto.Kzg.EvalToCoeff.ARM64.fixedRegions Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions Crypto.Kzg.RootsOfUnity.Qualified.ARM64.orderArea
  rw [(Crypto.Kzg.EvalToCoeff.ARM64.roots_entry_registers _ _).2.2.1,pc]
  rfl

def Fixed (rom : Region → Prop) (base : Word) (s : State) (r : Region) : Prop :=
  r = codeRegion base ∨ r ∈ parseRegions base s ∨ r ∈ coeffRegions base s ∨
  rom r

def scope (rom : Region → Prop) (base : Word) (s : State) (n : Nat) : BorrowScope :=
  ownership (buffers s n) (frame s) (Fixed rom base s)

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
