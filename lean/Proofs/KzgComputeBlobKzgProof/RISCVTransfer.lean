import Proofs.KzgComputeBlobKzgProof.RISCVPair

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.ARM64.Imported (canRead_write64 canWrite_write64 caller_region_contains_offset read8_of_cell)
open EthLib.Cryptography.Kzg (Blob TrustedSetup)
variable {rom : Region → Prop} {base : Addr} {s u : CPU} {n : Nat}
    {c : Invocation rom base s n}

variable {st : TrustedSetup} {v : CPU}

theorem Intact.setup (h : Intact c u) (setup : Setup (buffers s n) st s.mem) :
    Setup (buffers s n) st u.mem := by
  apply setup.keep c.mapping.toValid
  intro p hit
  exact (h.shared p (.inr (.inl hit)))

theorem Intact.blob (h : Intact c u) (args : ParseArgs base s u n) :
    inputBlob u = (Crypto.Kzg.BlobToPoly.RISCV64.inputVector (n := 4096) s.mem (s.reg 11#5)) := by
  have ptr : u.reg 10#5 = s.reg 11#5 := args.input
  unfold inputBlob Crypto.Kzg.BlobToPoly.RISCV64.inputVector
  rw [ptr]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have same := h.shared _ (.inl (caller_region_contains_offset _ c.mapping.input i hi))
  exact congrArg UInt8.ofBitVec (read8_of_cell _ same)

#print axioms Intact.blob
end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
