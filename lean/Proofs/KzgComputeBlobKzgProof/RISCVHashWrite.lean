import Proofs.KzgComputeBlobKzgProof.RISCVHashArgs

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside
  canRead_write64 canWrite_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
variable {c : Invocation rom base s size} {d : Invocation rom base t size}

def annotate (s u : CPU) (size : Nat) : CPU :=
  {u with mem := u.mem.write64 (buffers s size).transcript.base 131240#64}

theorem Idle.annotate_header (h : Idle c u) (ready : (buffers s size).Ready) :
    Idle c (annotate s u size) := by
  have outside (p : Address) (off : ¬(buffers s size).transcript.Contains p) :
      (annotate s u size).mem.cells p = u.mem.cells p := by
    refine write64_cells_outside u.mem (buffers s size).transcript.base p 131240#64 ?_
    exact Nat.le_trans (by change 8 ≤ 131240;decide) (caller_outside_delta _ ready.transcript_valid p off)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro p hit
    exact (outside p (fun owned => c.mapping.apart p hit
      (.inr (.inl (ready.transcript_inside p owned))))).trans (h.shared p hit)
  · intro p hit
    exact (outside p (fun owned => c.mapping.stackStorage p
      ⟨c.local_inside p (saves_inside c p hit),ready.transcript_inside p owned⟩)).trans (h.saved p hit)
  · exact fun p hit => canRead_write64 u.mem (buffers s size).transcript.base 131240#64 p 1 (h.read p hit)
  · intro p hit
    simp only [annotate,canWrite_write64]
    exact h.write p hit

private theorem read_written (m : Arm64.Memory) (p w : Address) : (m.write64 p w).read64 p = w := by
  simpa only [writeWords,Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
    writeWords_word m p (fun _ => w) 1 0 (by decide) (by decide)

theorem read_header (c : Invocation rom base s size) (ready : (buffers s size).Ready)
    (same : ∀ p, (buffers s size).scratch.Contains p → v.mem.cells p = (annotate s u size).mem.cells p) :
    v.mem.read64 (buffers s size).transcript.base = 131240#64 := by
  refine Eq.trans ?_ (read_written u.mem (buffers s size).transcript.base 131240#64)
  apply read64_eq_of_cells
  intro i
  exact same _ (ready.transcript_inside _ (caller_region_contains_offset _ ready.transcript_valid _
    (Nat.lt_trans i.isLt (by change 8 < 131240;decide))))

#print axioms read_header
end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
