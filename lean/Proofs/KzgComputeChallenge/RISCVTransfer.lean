import Proofs.KzgComputeChallenge.RISCVLaunch
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Kzg.ComputeCells.RISCV64 (inputBlob)
open EthLib.Cryptography.Kzg (Bytes48)

variable {base : Addr} {s u v w z : CPU} {size : Nat}
    {c : Invocation rom base s size}

theorem Intact.blob (h : Intact c u) (args : ParseArgs base s u size) :
    inputBlob u = inputBlob s := by
  have ptr : u.reg 10#5 = s.reg 10#5 := args.input
  unfold inputBlob Crypto.Kzg.BlobToPoly.RISCV64.inputVector
  rw [ptr]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have same := h.shared _ (.inl (caller_region_contains_offset _ c.mapping.input i hi))
  exact congrArg UInt8.ofBitVec (read8_of_cell _ same)

def readCommitment (s : CPU) (p : Address) : Bytes48 :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read8 (p + BitVec.ofNat 64 i.val))

def commitment (s : CPU) := readCommitment s (s.reg 11#5)

theorem commitment_listed (c : Invocation rom base s size) :
    Fixed rom base s (buffers s size).commit := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))

theorem Intact.commitment_eq (h : Intact c u) :
    readCommitment u (buffers s size).commit.base = commitment s := by
  unfold commitment readCommitment
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have same := h.shared _ (.inr ⟨_,commitment_listed c,
    caller_region_contains_offset _ c.mapping.commitmentValid i hi⟩)
  exact congrArg UInt8.ofBitVec (read8_of_cell _ same)

end Crypto.Kzg.ComputeChallenge.RISCV64
