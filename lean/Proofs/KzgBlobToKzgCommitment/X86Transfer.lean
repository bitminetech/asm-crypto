import Proofs.KzgBlobToKzgCommitment.X86Stable
import Proofs.KzgBlobToKzgCommitment.X86LinearPair
import Proofs.KzgBlobToKzgCommitment.X86Semantic

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.BlobToKzgCommitment.X86_64
open Crypto.Baseline (Address Region)
open X86
open Crypto.ARM64.Imported (canRead_write64 canWrite_write64 caller_region_contains_offset read8_of_cell)
open EthLib.Cryptography.Kzg (Blob TrustedSetup)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}
    {c : Invocation rom profile base s n}

variable {st : TrustedSetup} {v : Cpu}

def annotated (s u : Cpu) (n : Nat) := {u with mem := writeHeaders (buffers s n) u.mem}

theorem Idle.annotate (h : Idle c u) (ready : (buffers s n).Ready) :
    Idle c (annotated s u n) := by
  have outside (p : Address) (off : ¬(buffers s n).scratch.Contains p) :
      (annotated s u n).mem.read p = u.mem.read p :=
    writeHeaders_outside ready u.mem p (fun hp => off (ready.length_inside p hp))
      (fun hp => off (ready.arena_inside p hp))
  refine ⟨⟨?_,?_⟩⟩
  · intro p hit
    exact (outside p (fun work => c.mapping.apart p hit (.inr (.inl work)))).trans (h.shared p hit)
  · intro p hit
    exact (outside p (fun work => c.mapping.stackStorage p
      ⟨c.local_inside p (saves_inside c p hit),work⟩)).trans (h.saved p hit)

theorem Intact.setup (h : Intact c u) (setup : Setup (buffers s n) st (Crypto.X86_64.byteView s.mem)) :
    Setup (buffers s n) st (Crypto.X86_64.byteView u.mem) := by
  apply setup.keep c.mapping.toValid
  intro p hit
  exact same_cell_of_read (h.shared p (.inr (.inl hit)))

theorem stored (ready : (buffers s n).Ready)
    (same : ∀ p, (buffers s n).scratch.Contains p →
      v.mem.read p = (annotated s u n).mem.read p) :
    Prepared (buffers s n) (Crypto.X86_64.byteView u.mem) (Crypto.X86_64.byteView v.mem) := by
  apply Prepared.keep (prepared ready u.mem) ready
  exact fun p hit => same_cell_of_read (same p hit)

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

#print axioms stored
end Crypto.Kzg.BlobToKzgCommitment.X86_64
