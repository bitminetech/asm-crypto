import Proofs.KzgBlobToKzgCommitment.RISCVStable
import Proofs.KzgBlobToKzgCommitment.RISCVAdmission
import Proofs.KzgBlobToKzgCommitment.RISCVHeaders
import Proofs.KzgBlobToKzgCommitment.RISCVSemantic

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.ARM64.Imported (canRead_write64 canWrite_write64 caller_region_contains_offset read8_of_cell)
open EthLib.Cryptography.Kzg (Blob TrustedSetup)
variable {rom : Region → Prop} {base : Addr} {s u : CPU} {n : Nat}
    {c : Invocation rom base s n}

variable {st : TrustedSetup} {v : CPU}

def annotated (s u : CPU) (n : Nat) := {u with mem := writeHeaders (buffers s n) u.mem}

theorem Idle.annotate (h : Idle c u) (ready : (buffers s n).Ready) :
    Idle c (annotated s u n) := by
  have outside (p : Address) (off : ¬(buffers s n).scratch.Contains p) :
      (annotated s u n).mem.cells p = u.mem.cells p :=
    writeHeaders_outside ready u.mem p (fun hp => off (ready.length_inside p hp))
      (fun hp => off (ready.arena_inside p hp))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro p hit
    exact (outside p (fun work => c.mapping.apart p hit (.inr (.inl work)))).trans (h.shared p hit)
  · intro p hit
    exact (outside p (fun work => c.mapping.stackStorage p
      ⟨c.local_inside p (saves_inside c p hit),work⟩)).trans (h.saved p hit)

  · intro p hit
    have first := canRead_write64 u.mem (buffers s n).length.base 4096#64 p 1 (h.read p hit)
    have second := canRead_write64 _ (buffers s n).arena.base 168232#64 p 1 first
    simpa only [annotated,writeHeaders] using second
  · intro p hit
    simp only [annotated,writeHeaders,canWrite_write64]
    exact h.write p hit

theorem Intact.setup (h : Intact c u) (setup : Setup (buffers s n) st s.mem) :
    Setup (buffers s n) st u.mem := by
  apply setup.keep c.mapping.toValid
  intro p hit
  exact (h.shared p (.inr (.inl hit)))

theorem stored (ready : (buffers s n).Ready)
    (same : ∀ p, (buffers s n).scratch.Contains p →
      v.mem.cells p = (annotated s u n).mem.cells p) :
    Prepared (buffers s n) u.mem v.mem := by
  apply Prepared.keep (initialized ready u.mem) ready
  exact fun p hit => (same p hit)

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

#print axioms stored
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
