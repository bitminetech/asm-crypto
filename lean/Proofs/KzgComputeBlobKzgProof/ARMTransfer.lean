import Proofs.KzgComputeBlobKzgProof.ARMPair

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64
open Crypto.Baseline (Address Region)
open Arm64 (State)
open Crypto.ARM64.Imported (canRead_write64 canWrite_write64 caller_region_contains_offset read8_of_cell)
open EthLib.Cryptography.Kzg (Blob TrustedSetup)
variable {rom : Region → Prop} {base : Word} {s u : State} {n : Nat}
    {c : Invocation rom base s n}

variable {st : TrustedSetup} {v : State}

theorem Intact.setup (h : Intact c u) (setup : Setup (buffers s n) st s.mem) :
    Setup (buffers s n) st u.mem := by
  apply setup.keep c.mapping.toValid
  intro p hit
  exact (h.shared p (.inr (.inl hit)))

theorem Intact.blob (h : Intact c u) (args : ParseArgs base s u n) :
    inputBlob u = (Crypto.Kzg.BlobToPoly.ARM64.inputVector (n := 4096) s.mem (s.readReg64 .x1)) := by
  have ptr : u.readReg64 .x0 = s.readReg64 .x1 := args.input
  unfold inputBlob Crypto.Kzg.BlobToPoly.ARM64.inputVector
  rw [ptr]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have same := h.shared _ (.inl (caller_region_contains_offset _ c.mapping.input i hi))
  exact congrArg UInt8.ofBitVec (read8_of_cell _ same)

#print axioms Intact.blob
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
