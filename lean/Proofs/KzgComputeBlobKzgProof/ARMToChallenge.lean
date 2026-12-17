import Proofs.KzgComputeBlobKzgProof.ARMPhases
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside
  canRead_write64 canWrite_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
variable {c : Invocation rom base s size} {d : Invocation rom base t size}

variable {image : HashImage}

def hashLeg (base : Word) (s : State) (size : Nat) : Record :=
  record (hashTrace base (localStack s) (buffers s size).transcript.base)

theorem Decision.hash {env : Environment rom base s size} {k : Nat} {es : Record}
    {fpcr : BitVec 32}
    (past : Checked image c env fpcr k es u) (start : Decision c u)
    (valid : codeFor s = 0) :
    ∃ v, Checked image c env fpcr (k + 16) (es ++ hashLeg base s size) v ∧ Hashing c v := by
  have pc := start.site
  rw [if_pos valid] at pc
  obtain ⟨v,turn⟩ := launch_hash env es.length
    start.idle start.fit start.resume pc start.setup start.poly start.inputPtr start.z start.scalar start.dest
  have after := past.step turn.run (by change 8 ≤ 16;decide)
  rw [start.resume.stack] at after
  have ready := turn.call.ready
  have outside (p : Address) (off : ¬(buffers s size).transcript.Contains p) :
      (annotate s u size).mem.cells p = u.mem.cells p := by
    refine write64_cells_outside u.mem (buffers s size).transcript.base p 131240#64 ?_
    exact Nat.le_trans (by change 8 ≤ 131240;decide) (caller_outside_delta _ ready.transcript_valid p off)
  refine ⟨v,after,turn.call,turn.args,turn.intact,turn.header,turn.anchor,turn.link,
    turn.setup,turn.poly,turn.blob,turn.commitment,turn.dest,turn.scalar,?_,start.valid,?_⟩
  · apply (start.accepted valid).keep ready
    intro p hp
    exact (turn.preserved.scratch p (ready.poly_inside p hp)).trans
      (outside p (fun own => ready.poly_transcript p ⟨hp,own⟩))
  · intro p hp
    exact (turn.preserved.output p hp).trans ((outside p
      (fun own => ready.outputScratch p ⟨hp,ready.transcript_inside p own⟩)).trans (start.same p hp))

#print axioms Decision.hash
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
