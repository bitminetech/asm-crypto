import Proofs.KzgVerifyCellKzgProofBatch.ARMCommitmentDecision

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open Arm64 (State)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate

variable {c : Context} {l : Layout} {v : Input} {s t u : State} {p : Prefix}
  {key : KZGCommitment} {x : Point}

structure Selected (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix)
    (key : KZGCommitment) (s : State) : Prop where
  validated : Validated l v t p key s
  gate : Return c .commitments true s
  lt : p.size < v.commitments.size
  bytes : v.commitments[p.size] = key.bytes
  current : Entrance.Search.second s = (Table.source l v p.size).base

theorem Visit.select {test args body} (h : Visit c l v t p s test args body u)
    (b : Branch c u)
    (bytes : v.commitments[p.size]'h.invoke.lt = key.bytes)
    (good : validateKzgG1Point key.bytes = .ok x) :
    Selected c l v t p key u := by
  obtain ⟨zero,validated⟩ := h.accept bytes good
  exact ⟨validated,h.branch (ok := true) b zero,h.invoke.lt,bytes,
    (h.segment.saved h.invoke.start).2.2 rfl⟩

theorem Visit.refuse {test args body} {e : EthLib.Cryptography.Kzg.KzgError}
    (h : Visit c l v t p s test args body u) (b : Branch c u)
    (bad : validateKzgG1Point (v.commitments[p.size]'h.invoke.lt) = .error e) :
    Return c .commitments false u ∧ reference v = (13,none) := by
  obtain ⟨code,err⟩ := h.reject bad
  exact ⟨h.branch (ok := false) b code,err⟩

open Entrance.Search

theorem Selected.positioned (h : Selected c l v t p key s)
    (align : s.spAligned = true) (write : s.mem.canWrite (Block.addr s) 8 = true) :
    Positioned c l v (stack t) p key s := by
  have st := h.validated.state
  exact ⟨h.gate,st.table,h.lt,h.bytes,st.bind.sp,st.idx,h.current,align,write⟩

structure Advance (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix)
    (key : KZGCommitment) (s : State) : Prop where
  selected : Selected c l v t p key s
  run : Continue c l v (stack t) p key s

theorem Advance.next (h : Advance c l v t p key s) :
    Here c l v t (p.push key) (resumed p.keys key s) :=
  h.selected.validated.next h.run

theorem Advance.paired {w z : State}
    (h : Advance c l v t p key s) (g : Advance c l v w p key z)
    (same : stack t = stack w) :
    ∃ log, Entrance.Blocks.Path c s log (resumed p.keys key s) ∧
      Entrance.Blocks.Path c z log (resumed p.keys key z) ∧
      log.length ≤ 36 + 33 * p.size ∧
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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Commitments
