import Proofs.KzgComputeCells.X86Map
import Proofs.KzgComputeBlobKzgProof.X86Entry
import Proofs.KzgComputeBlobKzgProof.X86Fragments
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def buffers (s : Cpu) (n : Nat) : Buffers := ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rdx, s.regs.get .rcx, n, s.regs.get .r8⟩
def frame (s : Cpu) := stackRegion (s.regs.get .rsp) 2632
def countAddress (base : Val) := inputAddress base x86CountDelta
def countArea (base : Val) : Region := ⟨countAddress base,8⟩

def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def codeRegion (profile : Profile) (base : Val) : Region := ⟨base,byteLength profile.bytes⟩
def parseRegions (base : Val) (s : Cpu) :=
  (Crypto.Kzg.BlobToPoly.X86_64.fixedRegions (parseBase base) {s with regs := s.regs.set .rsi (countAddress base)}).drop 1

theorem parse_fixed (base : Val) (s u : Cpu) (arg : u.regs.get .rsi = countAddress base) :
    Crypto.Kzg.BlobToPoly.X86_64.fixedRegions (parseBase base) u = incoming u :: parseRegions base s := by
  unfold Crypto.Kzg.BlobToPoly.X86_64.fixedRegions Crypto.Kzg.BlobToPoly.X86_64.countArea
  rw [arg]
  rfl

def Fixed (rom : Region → Prop) (profile : Profile) (base : Val) (s : Cpu) (r : Region) : Prop :=
  r = codeRegion profile base ∨ r ∈ parseRegions base s ∨ rom r ∨ r = incoming s

def scope (rom : Region → Prop) (profile : Profile) (base : Val) (s : Cpu) (n : Nat) : BorrowScope :=
  ownership (buffers s n) (frame s) (Fixed rom profile base s)

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
