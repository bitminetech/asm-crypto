import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LoopPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)


variable {s u : Cpu} {b : Buffers} {q : Request} {base : BitVec 64} {k : Nat}

def statusWord (s : Cpu) := s.regs.get .rax

def reposition (s : Cpu) (dest : BitVec 64) := (statusFlags s).setRip dest

theorem reposition_stable (dest : BitVec 64) (s : Cpu) (live : s.ms = none) :
    Unchanged s (reposition s dest) ∧ statusWord (reposition s dest) = statusWord s := by
  exact ⟨⟨rfl,rfl,live⟩,rfl⟩

theorem Working.repositioned (h : Working s b q k) (dest : BitVec 64) :
    Working (reposition s dest) b q k ∧ ∀ p, cursor (reposition s dest) p = cursor s p := by
  refine ⟨⟨h.ready,h.payload,h.table,h.commitments,h.commitmentIndices,h.cellIndices,h.cells,h.proofs,
    h.dest,h.m,h.n,h.live,⟨h.frame.valid,h.frame.apart,h.frame.inputs⟩⟩,?_⟩
  intro p
  cases p <;> rfl

/-- The encoder has no conditional return check. -/
inductive StatusSite where
  | commit
  | indices
  | proof
  | cell
  | hash

namespace StatusSite

def call : StatusSite → CallSite
  | .commit => .validate
  | .indices => .indices
  | .proof => .proof
  | .cell => .parse
  | .hash => .hash

def branch : StatusSite → Block
  | .commit => .commitBad
  | .indices => .indicesBad
  | .proof => .proofBad
  | .cell => .cellBad
  | .hash => .hashBad

def ok : StatusSite → Block
  | .commit => .commitAdvance
  | .indices => .startProof
  | .proof => .proofAdvance
  | .cell => .cellAdvance
  | .hash => .encodeArgs

def error : StatusSite → ReturnSite
  | .commit => .badCommit
  | .indices => .forward
  | .proof => .badProof
  | .cell => .forward
  | .hash => .forward

def dest (c : StatusSite) (v : BitVec 64) : Block :=
  if v = 0 then c.ok else .leave c.error

theorem located (c : StatusSite) (pc : s.rip = c.call.link base) :
    Located base c.branch s := by
  cases c <;> exact pc

theorem jumped (c : StatusSite) (pc : s.rip = c.call.link base) (live : s.ms = none)
    (valid : BranchTargets base) :
    c.branch.eval s = reposition s (base + BitVec.ofNat 64 (c.dest (statusWord s)).offset) := by
  cases c
  · change execute commitBad s = _
    have toError : canonical (s.rip + 308#64) = true := by
      rw [pc,CallSite.link,BitVec.add_assoc]
      exact valid (.leave .badCommit)
    rw [commitBad_effect s live toError]
    unfold dest statusWord
    by_cases zero : s.regs.get .rax = 0
    · rw [if_pos zero,if_pos zero,pc,CallSite.link,BitVec.add_assoc]
      rfl
    · rw [if_neg zero,if_neg zero,pc,CallSite.link,BitVec.add_assoc]
      rfl
  · change execute indicesBad s = _
    have toError : canonical (s.rip + 193#64) = true := by
      rw [pc,CallSite.link,BitVec.add_assoc]
      exact valid (.leave .forward)
    rw [indicesBad_effect s live toError]
    unfold dest statusWord
    by_cases zero : s.regs.get .rax = 0
    · rw [if_pos zero,if_pos zero,pc,CallSite.link,BitVec.add_assoc]
      rfl
    · rw [if_neg zero,if_neg zero,pc,CallSite.link,BitVec.add_assoc]
      rfl
  · change execute proofBad s = _
    have toError : canonical (s.rip + 242#64) = true := by
      rw [pc,CallSite.link,BitVec.add_assoc]
      exact valid (.leave .badProof)
    rw [proofBad_effect s live toError]
    unfold dest statusWord
    by_cases zero : s.regs.get .rax = 0
    · rw [if_pos zero,if_pos zero,pc,CallSite.link,BitVec.add_assoc]
      rfl
    · rw [if_neg zero,if_neg zero,pc,CallSite.link,BitVec.add_assoc]
      rfl
  · change execute cellBad s = _
    have toError : canonical (s.rip + 80#64) = true := by
      rw [pc,CallSite.link,BitVec.add_assoc]
      exact valid (.leave .forward)
    rw [cellBad_effect s live toError]
    unfold dest statusWord
    by_cases zero : s.regs.get .rax = 0
    · rw [if_pos zero,if_pos zero,pc,CallSite.link,BitVec.add_assoc]
      rfl
    · rw [if_neg zero,if_neg zero,pc,CallSite.link,BitVec.add_assoc]
      rfl
  · change execute hashBad s = _
    have toError : canonical (s.rip + 24#64) = true := by
      rw [pc,CallSite.link,BitVec.add_assoc]
      exact valid (.leave .forward)
    rw [hashBad_effect s live toError]
    unfold dest statusWord
    by_cases zero : s.regs.get .rax = 0
    · rw [if_pos zero,if_pos zero,pc,CallSite.link,BitVec.add_assoc]
      rfl
    · rw [if_neg zero,if_neg zero,pc,CallSite.link,BitVec.add_assoc]
      rfl

theorem step (c : StatusSite) (pc : s.rip = c.call.link base) (live : s.ms = none)
    (valid : BranchTargets base) :
    let u := c.branch.eval s
    Path base s [(c.branch,s)] u ∧ Located base (c.dest (statusWord s)) u ∧
      Unchanged s u ∧ statusWord u = statusWord s ∧
      (∀ p, cursor u p = cursor s p) ∧
      (∀ {b q k}, Working s b q k → Working u b q k) := by
  refine ⟨Walk.one (c.located pc),?_⟩
  rw [c.jumped pc live valid]
  have steady := reposition_stable (base + BitVec.ofNat 64 (c.dest (statusWord s)).offset) s live
  refine ⟨rfl,steady.1,steady.2,?_,fun h => (h.repositioned _).1⟩
  intro p
  cases p <;> rfl

#print axioms step
end StatusSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
