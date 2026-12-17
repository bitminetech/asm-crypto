import Proofs.KzgComputeCells.RISCVMap
import Proofs.KzgComputeCellsAndKzgProofs.RISCVEntry
import Proofs.KzgComputeCellsAndKzgProofs.RISCVFragments
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
import Proofs.KzgComputeCellsAndKzgProofs.RISCVWrapper
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def buffers (s : CPU) (n : Nat) : Buffers :=
  ⟨s.reg 10#5, s.reg 11#5, s.reg 12#5, n, s.reg 13#5, s.reg 14#5⟩
def frame (s : CPU) := stackRegion (s.reg 2#5) 2704
def countAddress (base : Addr) := inputAddress base riscvCountDelta
def countArea (base : Addr) : Region := ⟨countAddress base,8⟩

def codeRegion (base : Addr) : Region := ⟨base,byteLength riscvInstructions + 2⟩
def coeffRegions (base : Addr) (s : CPU) := Crypto.Kzg.EvalToCoeff.RISCV64.constants (coeffBase base) s

theorem coeff_fixed (base : Addr) (s u : CPU) :
    Crypto.Kzg.EvalToCoeff.RISCV64.constants (coeffBase base) u = coeffRegions base s := by
  simp only [coeffRegions,Crypto.Kzg.EvalToCoeff.RISCV64.constants,Crypto.Kzg.EvalToCoeff.RISCV64.rootsReferenceCpu,
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.orderArea,
    Crypto.RISCV64.reg_put,if_true]
  all_goals rfl

def Fixed (rom : Region → Prop) (base : Addr) (s : CPU) (r : Region) : Prop :=
  r = codeRegion base ∨ r = countArea base ∨
  (∃ i, r = Crypto.Kzg.BlobToPoly.RISCV64.imageArea (parseBase base) i) ∨
  r = Crypto.Kzg.BlobToPoly.RISCV64.poolArea (parseBase base) ∨ r = Crypto.Kzg.BlobToPoly.RISCV64.radixArea (parseBase base) ∨
  r = Crypto.Kzg.EvalToCoeff.RISCV64.codeRegion (coeffBase base) ∨ r = Crypto.Kzg.EvalToCoeff.RISCV64.reversalRegion (coeffBase base) ∨
  (∃ i, r = Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (Crypto.Kzg.EvalToCoeff.RISCV64.rootsBase (coeffBase base)) i) ∨
  r ∈ coeffRegions base s ∨
  rom r

def scope (rom : Region → Prop) (base : Addr) (s : CPU) (n : Nat) : BorrowScope :=
  ownership (buffers s n) (frame s) (Fixed rom base s)

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
