import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLoopPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)


variable {s u : CPU} {b : Buffers} {q : Request} {base : BitVec 64} {k : Nat}

def statusWord (s : CPU) := s.reg 10

def reposition (s : CPU) (dest : BitVec 64) := {s with pc := dest}

theorem reposition_stable (dest : BitVec 64) (s : CPU) :
    Unchanged s (reposition s dest) ∧ statusWord (reposition s dest) = statusWord s := by
  exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem Working.repositioned (h : Working s b q k) (dest : BitVec 64) :
    Working (reposition s dest) b q k ∧ ∀ p, cursor (reposition s dest) p = cursor s p := by
  refine ⟨⟨h.ready,h.payload,h.table,h.commitments,h.commitmentIndices,h.cellIndices,h.cells,h.proofs,
    h.dest,h.result,h.m,h.n⟩,?_⟩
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

theorem located (c : StatusSite) (pc : s.pc = c.call.link base) :
    Located base c.branch s := by
  cases c <;> exact pc

theorem jumped (c : StatusSite) (pc : s.pc = c.call.link base) :
    c.branch.eval s = reposition s (base + BitVec.ofNat 64 (c.dest (statusWord s)).offset) := by
  cases c
  · change run commitBad s = _
    rw [commitBad_effect s]
    unfold dest statusWord
    by_cases zero : s.reg 10 = 0
    · rw [if_pos zero,if_pos zero]
      simp only [CPU.advance,reposition,pc,CallSite.link,BitVec.add_assoc]
      rfl
    · rw [if_neg zero,if_neg zero]
      simp only [CPU.advance,reposition,pc,CallSite.link,BitVec.add_assoc]
      rfl
  · change run indicesBad s = _
    rw [indicesBad_effect s]
    unfold dest statusWord
    by_cases zero : s.reg 10 = 0
    · rw [if_pos zero,if_pos zero]
      simp only [CPU.advance,reposition,pc,CallSite.link,BitVec.add_assoc]
      rfl
    · rw [if_neg zero,if_neg zero]
      simp only [CPU.advance,reposition,pc,CallSite.link,BitVec.add_assoc]
      rfl
  · change run proofBad s = _
    rw [proofBad_effect s]
    unfold dest statusWord
    by_cases zero : s.reg 10 = 0
    · rw [if_pos zero,if_pos zero]
      simp only [CPU.advance,reposition,pc,CallSite.link,BitVec.add_assoc]
      rfl
    · rw [if_neg zero,if_neg zero]
      simp only [CPU.advance,reposition,pc,CallSite.link,BitVec.add_assoc]
      rfl
  · change run cellBad s = _
    rw [cellBad_effect s]
    unfold dest statusWord
    by_cases zero : s.reg 10 = 0
    · rw [if_pos zero,if_pos zero]
      simp only [CPU.advance,reposition,pc,CallSite.link,BitVec.add_assoc]
      rfl
    · rw [if_neg zero,if_neg zero]
      simp only [CPU.advance,reposition,pc,CallSite.link,BitVec.add_assoc]
      rfl
  · change run hashBad s = _
    rw [hashBad_effect s]
    unfold dest statusWord
    by_cases zero : s.reg 10 = 0
    · rw [if_pos zero,if_pos zero]
      simp only [CPU.advance,reposition,pc,CallSite.link,BitVec.add_assoc]
      rfl
    · rw [if_neg zero,if_neg zero]
      simp only [CPU.advance,reposition,pc,CallSite.link,BitVec.add_assoc]
      rfl

theorem step (c : StatusSite) (pc : s.pc = c.call.link base) :
    let u := c.branch.eval s
    Path base s [(c.branch,s)] u ∧ Located base (c.dest (statusWord s)) u ∧
      Unchanged s u ∧ statusWord u = statusWord s ∧
      (∀ p, cursor u p = cursor s p) ∧
      (∀ {b q k}, Working s b q k → Working u b q k) := by
  refine ⟨Walk.one (c.located pc),?_⟩
  rw [c.jumped pc]
  have steady := reposition_stable (base + BitVec.ofNat 64 (c.dest (statusWord s)).offset) s
  refine ⟨rfl,steady.1,steady.2,?_,fun h => (h.repositioned _).1⟩
  intro p
  cases p <;> rfl

#print axioms step
end StatusSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
