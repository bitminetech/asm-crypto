import Proofs.KzgVerifyCellKzgProofBatch.RISCVCommitmentDecision

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)

variable {c : Context} {l : Layout} {v : Input} {s t u : CPU} {p : Prefix}
  {key : KZGCommitment} {x : Point}

structure Selected (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix)
    (key : KZGCommitment) (s : CPU) : Prop where
  validated : Validated l v t p key s
  gate : Return c .commitments true s
  lt : p.size < v.commitments.size
  bytes : v.commitments[p.size] = key.bytes
  current : Entrance.Search.second s = (Table.source l v p.size).base

theorem Visit.select {env m test args body f} (h : Visit c l v t p s env m test args body f u)
    (b : Branch c (after (keyRow l v p) c (tested .commitments s) u))
    (bytes : v.commitments[p.size]'h.invoke.lt = key.bytes)
    (good : validateKzgG1Point key.bytes = .ok x) :
    Selected c l v t p key (after (keyRow l v p) c (tested .commitments s) u) := by
  obtain ⟨zero,validated⟩ := h.accept bytes good
  exact ⟨validated,h.branch (ok := true) b zero,h.invoke.lt,bytes,
    (h.segment.saved h.invoke.start).2.2 rfl⟩

theorem Visit.refuse {env m test args body f} {e : EthLib.Cryptography.Kzg.KzgError}
    (h : Visit c l v t p s env m test args body f u) (b : Branch c (after (keyRow l v p) c (tested .commitments s) u))
    (bad : validateKzgG1Point (v.commitments[p.size]'h.invoke.lt) = .error e) :
    Return c .commitments false (after (keyRow l v p) c (tested .commitments s) u) ∧ reference v = (13,none) := by
  obtain ⟨code,err⟩ := h.reject bad
  exact ⟨h.branch (ok := false) b code,err⟩

open Entrance.Search

theorem Selected.positioned (h : Selected c l v t p key s)
    (write : W s.mem (Block.addr s)) :
    Positioned c l v (stack t) p key s := by
  have st := h.validated.state
  exact ⟨h.gate,st.table,h.lt,h.bytes,st.bind.sp,st.idx,h.current,write⟩

structure Advance (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix)
    (key : KZGCommitment) (s : CPU) : Prop where
  selected : Selected c l v t p key s
  run : Continue c l v (stack t) p key s

theorem Advance.next (h : Advance c l v t p key s) :
    Here c l v t (p.push key) (resumed p.keys key s) :=
  h.selected.validated.next h.run

theorem Advance.paired {w z : CPU}
    (h : Advance c l v t p key s) (g : Advance c l v w p key z)
    (same : stack t = stack w) :
    ∃ log, Entrance.Blocks.Path c s log (resumed p.keys key s) ∧
      Entrance.Blocks.Path c z log (resumed p.keys key z) ∧
      log.length ≤ 69 + 64 * p.size ∧
      Here c l v t (p.push key) (resumed p.keys key s) ∧
      Here c l v w (p.push key) (resumed p.keys key z) := by
  have other := g.run
  rw [← same] at other
  obtain ⟨log,left,right,len⟩ := h.run.paired other
  exact ⟨log,left,right,len,h.next,g.next⟩

#print axioms Visit.select
#print axioms Visit.refuse
#print axioms Selected.positioned
#print axioms Advance.next
#print axioms Advance.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
