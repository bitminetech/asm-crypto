import Proofs.KzgComputeBlobKzgProof.X86Pair

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64
open Crypto.Baseline (Address Region)
open X86
open Crypto.ARM64.Imported (canRead_write64 canWrite_write64 caller_region_contains_offset read8_of_cell)
open EthLib.Cryptography.Kzg (Blob TrustedSetup)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}
    {c : Invocation rom profile base s n}

variable {st : TrustedSetup} {v : Cpu}


theorem Intact.setup (h : Intact c u) (setup : Setup (buffers s n) st (Crypto.X86_64.byteView s.mem)) :
    Setup (buffers s n) st (Crypto.X86_64.byteView u.mem) := by
  apply setup.keep c.mapping.toValid
  intro p hit
  exact same_cell_of_read (h.shared p (.inr (.inl hit)))

theorem Intact.blob (h : Intact c u) (args : ParseArgs base s u n) :
    inputBlob u = (Crypto.Kzg.BlobToPoly.X86_64.inputVector (n := 4096) s.mem (s.regs.get .rsi)) := by
  have ptr : u.regs.get .rdi = s.regs.get .rsi := args.input
  unfold inputBlob Crypto.Kzg.BlobToPoly.X86_64.inputVector
  rw [ptr]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have same := h.shared _ (.inl (caller_region_contains_offset _ c.mapping.input i hi))
  exact congrArg UInt8.ofBitVec same

#print axioms Intact.blob
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
