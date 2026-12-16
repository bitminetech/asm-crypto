import Proofs.KzgComputeCells.X86Frame
import Proofs.KzgComputeCells.X86Entry
import Proofs.KzgComputeCells.X86Fragments
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def buffers (s : Cpu) (n : Nat) : Buffers := ⟨s.regs.get .rdi, s.regs.get .rsi, n, s.regs.get .rdx⟩
def frame (s : Cpu) := stackRegion (s.regs.get .rsp) 472
def countAddress (base : Val) := inputAddress base x86CountDelta
def countArea (base : Val) : Region := ⟨countAddress base,8⟩

def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def codeRegion (profile : Profile) (base : Val) : Region := ⟨base,byteLength profile.bytes⟩
def Profile.coeff : Profile → Crypto.Kzg.EvalToCoeff.X86_64.Profile
  | .baseline => .baseline
  | .sha => .sha
def Profile.extend : Profile → Crypto.Kzg.ExtendedCells.X86_64.Profile
  | .baseline => .baseline
  | .sha => .sha

def parseRegions (base : Val) (s : Cpu) :=
  (Crypto.Kzg.BlobToPoly.X86_64.fixedRegions (parseBase base) {s with regs := s.regs.set .rsi (countAddress base)}).drop 1
def coeffRegions (profile : Profile) (base : Val) (s : Cpu) :=
  (Crypto.Kzg.EvalToCoeff.X86_64.fixedRegions profile.coeff (coeffBase base) s).drop 1
def extendRegions (profile : Profile) (base : Val) (s : Cpu) :=
  ((Crypto.Kzg.ExtendedCells.X86_64.fixedRegions profile.extend (extendBase base) s).drop 1).dropLast

theorem parse_fixed (base : Val) (s u : Cpu) (arg : u.regs.get .rsi = countAddress base) :
    Crypto.Kzg.BlobToPoly.X86_64.fixedRegions (parseBase base) u = incoming u :: parseRegions base s := by
  unfold Crypto.Kzg.BlobToPoly.X86_64.fixedRegions Crypto.Kzg.BlobToPoly.X86_64.countArea
  rw [arg]
  rfl

theorem coeff_fixed (profile : Profile) (base : Val) (s u : Cpu) :
    Crypto.Kzg.EvalToCoeff.X86_64.fixedRegions profile.coeff (coeffBase base) u =
      incoming u :: coeffRegions profile base s := by rfl

theorem extend_fixed (profile : Profile) (base : Val) (s u : Cpu) :
    Crypto.Kzg.ExtendedCells.X86_64.fixedRegions profile.extend (extendBase base) u =
      incoming u :: (extendRegions profile base s ++ [Crypto.Kzg.ExtendedCells.X86_64.coeff u]) := by rfl

def Fixed (profile : Profile) (base : Val) (s : Cpu) (r : Region) : Prop :=
  r = codeRegion profile base ∨ r ∈ parseRegions base s ∨ r ∈ coeffRegions profile base s ∨
  r ∈ extendRegions profile base s ∨ r = incoming s

def scope (profile : Profile) (base : Val) (s : Cpu) (n : Nat) : BorrowScope :=
  ownership (buffers s n) (frame s) (Fixed profile base s)

end Crypto.Kzg.ComputeCells.X86_64
