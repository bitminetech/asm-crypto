import Proofs.KzgComputeChallenge.X86Launch
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Kzg.ComputeCells.X86_64 (inputBlob)
open EthLib.Cryptography.Kzg (Bytes48)

variable {profile : Profile} {base : Val} {s u v w z : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}

theorem Intact.blob (h : Intact c u) (args : ParseArgs base s u size) :
    inputBlob u = inputBlob s := by
  have ptr : u.regs.get .rdi = s.regs.get .rdi := args.input
  unfold inputBlob Crypto.Kzg.BlobToPoly.X86_64.inputVector
  rw [ptr]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have same := h.shared _ (.inl (caller_region_contains_offset _ c.mapping.input i hi))
  exact congrArg UInt8.ofBitVec same

def readCommitment (s : Cpu) (p : Address) : Bytes48 :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read (p + BitVec.ofNat 64 i.val))

def commitment (s : Cpu) := readCommitment s (s.regs.get .rsi)

theorem commitment_listed (c : Invocation rom profile base s size) :
    Fixed rom profile base s (buffers s size).commit := .inr (.inr (.inl rfl))

theorem Intact.commitment_eq (h : Intact c u) :
    readCommitment u (buffers s size).commit.base = commitment s := by
  unfold commitment readCommitment
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have same := h.shared _ (.inr ⟨_,commitment_listed c,
    caller_region_contains_offset _ c.mapping.commitmentValid i hi⟩)
  exact congrArg UInt8.ofBitVec same

end Crypto.Kzg.ComputeChallenge.X86_64
