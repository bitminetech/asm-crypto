import Proofs.KzgComputeBlobKzgProof.X86Phases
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

variable {image : HashImage}

def hashLeg (base : Val) (s : Cpu) (size : Nat) : Record :=
  record (hashTrace base (s.regs.get .rsp - 56#64) (buffers s size).transcript.base)

theorem Decision.hash {env : Environment c} {k : Nat} {es : Record}

    (past : Checked image c env k es u) (start : Decision c u)
    (target : X86.canonical (hashBase base) = true) (valid : codeFor s = 0) :
    ∃ v, Checked image c env (k + 16) (es ++ hashLeg base s size) v ∧ Hashing c v := by
  have pc := start.site
  rw [if_pos valid] at pc
  obtain ⟨v,turn⟩ := launch_hash env es.length target
    start.idle start.fit start.resume pc start.setup start.inputPtr start.z start.poly start.dest
  have after := past.step turn.run (by change 6 ≤ 16;decide)
  rw [start.resume.stack] at after
  have ready := turn.call.ready
  have outside (p : Address) (off : ¬(buffers s size).transcript.Contains p) :
      (annotate s u size).mem.read p = u.mem.read p := by
    apply (MemoryEffect.write .q (buffers s size).transcript.base 131240#64).frame
    rintro ⟨i,hi,rfl⟩
    exact off (caller_region_contains_offset _ ready.transcript_valid _
      (Nat.lt_trans (show i < 8 from hi) (by change 8 < 131240;decide)))
  refine ⟨v,after,turn.call,turn.args,turn.intact,turn.header,turn.anchor,turn.link,
    turn.setup,turn.blob,turn.commitment,turn.dest,turn.poly,?_,start.valid,?_⟩
  · apply (start.accepted valid).keep ready
    intro p hp
    apply Crypto.Kzg.FrPow.X86_64.same_cell_of_read
    exact (turn.preserved.scratch p (ready.poly_inside p hp)).trans
      (outside p (fun own => ready.poly_transcript p ⟨hp,own⟩))
  · intro p hp
    exact (turn.preserved.output p hp).trans ((outside p
      (fun own => ready.outputScratch p ⟨hp,ready.transcript_inside p own⟩)).trans (start.same p hp))

#print axioms Decision.hash
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
