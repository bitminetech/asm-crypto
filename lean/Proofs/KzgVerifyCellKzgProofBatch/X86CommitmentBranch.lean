import Proofs.KzgVerifyCellKzgProofBatch.X86CommitmentDecision

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate

variable {c : Context} {l : Layout} {v : Input} {s t u : Cpu} {p : Prefix}
  {key : KZGCommitment} {x : Point}

structure Selected (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (key : KZGCommitment) (s : Cpu) : Prop where
  validated : Validated l v t p key s
  gate : Return c .commitments true s
  lt : p.size < v.commitments.size
  bytes : v.commitments[p.size] = key.bytes

theorem Visit.select {test args body} (h : Visit c l v t p s test args body u)
    (b : Branch c u)
    (bytes : v.commitments[p.size]'h.invoke.lt = key.bytes)
    (good : validateKzgG1Point key.bytes = .ok x) :
    Selected c l v t p key u := by
  obtain ⟨zero,validated⟩ := h.accept bytes good
  exact ⟨validated,h.branch (ok := true) b zero,h.invoke.lt,bytes⟩

theorem Visit.refuse {test args body} {e : EthLib.Cryptography.Kzg.KzgError}
    (h : Visit c l v t p s test args body u) (b : Branch c u)
    (bad : validateKzgG1Point (v.commitments[p.size]'h.invoke.lt) = .error e) :
    Return c .commitments false u ∧ reference v = (13,none) := by
  obtain ⟨code,err⟩ := h.reject bad
  exact ⟨h.branch (ok := false) b code,err⟩

open Entrance.Search

theorem Selected.positioned (h : Selected c l v t p key s)
    (multiply : Crypto.HMACSHA256.X86_64.PermittedAccesses c.auth (gated .commitments s)
      Spill.multiply (Spill.operand (gated .commitments s)))
    (clear : Block.Allowed c .reset (passed s)) :
    Positioned c l v (stack t) p key s := by
  have st := h.validated.state
  exact ⟨h.gate,st.table,h.lt,h.bytes,st.bind.sp,st.idx,st.bind.keys,multiply,clear⟩

structure Advance (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (key : KZGCommitment) (s : Cpu) : Prop where
  selected : Selected c l v t p key s
  run : Continue c l v (stack t) p key s
  target : canonical (c.base + 565#64) = true
  rights : Grants c .commitments .test (resumed p.keys key s)

theorem Advance.next (h : Advance c l v t p key s) :
    Here c l v t (p.push key) (resumed p.keys key s) :=
  h.selected.validated.next h.run h.target h.rights

theorem Advance.paired {w z : Cpu}
    (h : Advance c l v t p key s) (g : Advance c l v w p key z)
    (same : stack t = stack w) :
    ∃ log, Spill.Path c s log (resumed p.keys key s) ∧
      Spill.Path c z log (resumed p.keys key z) ∧
      log.length ≤ 51 + 42 * p.size ∧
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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
