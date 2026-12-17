import Proofs.KzgComputeBlobKzgProof.X86HashArgs

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}

open X86
open Crypto.Kzg.FrPow.X86_64 (abiPlatform same_cell_of_read)
open Crypto.X86_64 (byteView read64_write64 byteView_read64 MemoryEffect)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (KeepsBorrowed)

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

def annotate (s u : Cpu) (size : Nat) : Cpu :=
  {u with mem := u.mem.writeSize .q (buffers s size).transcript.base 131240#64}

theorem Idle.annotate_header (h : Idle c u) (ready : (buffers s size).Ready) :
    Idle c (annotate s u size) := by
  have outside (p : Address) (off : ¬(buffers s size).transcript.Contains p) :
      (annotate s u size).mem.read p = u.mem.read p := by
    apply (MemoryEffect.write .q (buffers s size).transcript.base 131240#64).frame
    rintro ⟨i,hi,rfl⟩
    exact off (caller_region_contains_offset _ ready.transcript_valid _
      (Nat.lt_trans (show i < 8 from hi) (by change 8 < 131240;decide)))
  refine ⟨⟨?_,?_⟩⟩
  · intro p hit
    exact (outside p (fun owned => c.mapping.apart p hit
      (.inr (.inl (ready.transcript_inside p owned))))).trans (h.shared p hit)
  · intro p hit
    exact (outside p (fun owned => c.mapping.stackStorage p
      ⟨c.local_inside p (saves_inside c p hit),ready.transcript_inside p owned⟩)).trans (h.saved p hit)

theorem read_header (c : Invocation rom profile base s size) (ready : (buffers s size).Ready)
    (same : ∀ p, (buffers s size).scratch.Contains p → v.mem.read p = (annotate s u size).mem.read p) :
    v.mem.readSize .q (buffers s size).transcript.base = 131240#64 := by
  refine Eq.trans ?_ (read64_write64 u.mem (buffers s size).transcript.base 131240#64)
  rw [byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro i
  apply same_cell_of_read
  exact same _ (ready.transcript_inside _ (caller_region_contains_offset _ ready.transcript_valid _
    (Nat.lt_trans i.isLt (by change 8 < 131240;decide))))

#print axioms read_header
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
