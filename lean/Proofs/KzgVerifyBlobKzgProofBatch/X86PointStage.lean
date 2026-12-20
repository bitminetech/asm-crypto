import Proofs.KzgVerifyBlobKzgProofBatch.X86Gate

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open X86
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerEncoded)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {base : Address} {p : Placement} {s u : Cpu} {adx : Bool} {auth : Authority}


open EthLib.Cryptography.Kzg (Bytes48)

inductive Stage (r : PointRow) (p : Placement) (base : Address) (adx : Bool) (auth : Authority) (s : Cpu) :
    List (Crypto.X86_64.Event) → List Crypto.X86_64.Event → Cpu → Prop where
  | call {args body t} (start : Start r p base adx auth s)
      (valid : r.Valid)
      (input : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.input)
      (scratch : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.scratch)
      (run : Segment r p base adx auth s args body t) : Stage r p base adx auth s args body t

theorem Stage.post {args body} (h : Stage r p base adx auth s args body u) :
    u.rip = link r base ∧
    PointResult (r.read (Crypto.X86_64.byteView s.mem)) r.output.base (Crypto.X86_64.byteView u.mem) (u.regs.get .rax) ∧
    ∀ q, r.scratch.Contains q → ¬r.output.Contains q → (Crypto.X86_64.byteView u.mem).cells q = (Crypto.X86_64.byteView s.mem).cells q := by
  cases h with
  | call start valid input scratch run =>
    exact ⟨run.pc,run.value start valid input,run.writes start scratch⟩

theorem Stage.column {args body} {b : BlobRow} {src : Region} {proof : Bool} {c : Bytes48}
    (h : Stage (b.point src proof) p base adx auth s args body u)
    (read : (b.point src proof).read (Crypto.X86_64.byteView s.mem) = c) :
    let dest := (if proof then Column.pg else Column.cg).cell b.scratch b.count b.index
    PointResult c dest.base (Crypto.X86_64.byteView u.mem) (u.regs.get .rax) ∧ Limited b dest (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) := by
  obtain ⟨_,value,frame⟩ := h.post
  rw [read,Column.point_output] at value
  rw [Column.point_output] at frame
  exact ⟨value,frame⟩

#print axioms Stage.post
#print axioms Stage.column
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
