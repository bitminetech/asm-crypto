import Proofs.KzgVerifyCellKzgProofBatch.RISCVCommitmentReach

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

open Entrance.Search (Permissions resumed)
open Entrance.Arrays (Keep)
open Crypto.KzgValidateG1.RISCV64 (instructionBound Event scopeAt)
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.RISCV64.SailPort

structure Journal where
  rounds : List Round
  exitLog : List (List Access)

def spent (rs : List Round) := (rs.map Round.length).sum
def Journal.length (j : Journal) := spent j.rounds + j.exitLog.length

theorem spent_append (rs : List Round) (r : Round) :
    spent (rs ++ [r]) = spent rs + r.length := by
  simp [spent]

inductive Loop (c : Context) (l : Layout) (v : Input) (t first : CPU) :
    Journal → Option Prefix → CPU → Prop where
  | complete {rs p s log} (prev : Reach c l v t first rs p s)
      (endRows : p.size = v.commitments.size)
      (guardPath : Entrance.Blocks.Path c s log (tested .commitments s)) :
      Loop c l v t first ⟨rs,log⟩ (some p) (tested .commitments s)
  | error {rs p s r u} (prev : Reach c l v t first rs p s)
      (last : Step c l v t p s r none u) :
      Loop c l v t first ⟨rs ++ [r],[]⟩ none u

variable {first other w z : CPU} {rs : List Round}

private theorem finish (fuel : Nat)
    (a : Supply c l v t first) (b : Supply c l v w other)
    (same : stack t = stack w)
    (h : Reach c l v t first rs p s) (g : Reach c l v w other rs p z)
    (enough : v.commitments.size ≤ p.size + fuel) :
    ∃ log signal out last, Journal.length log ≤
      spent rs + fuel * allowance c v.commitments.size + 1 ∧
      Loop c l v t first log signal out ∧ Loop c l v w other log signal last := by
  induction fuel generalizing rs p s z with
  | zero =>
    have ge : ¬p.size < v.commitments.size := by omega
    obtain ⟨log,l,r,n,done,_⟩ := h.active.here.pairedExit g.active.here ge
    refine ⟨⟨rs,log⟩,some p,_,_,?_,.complete h done l,.complete g done r⟩
    simp [Journal.length,n]
  | succ fuel ih =>
    by_cases lt : p.size < v.commitments.size
    · obtain ⟨r,signal,u,y,bound,one,two⟩ := a.step b h g same lt
      rw [Nat.succ_mul]
      cases signal with
      | none =>
        refine ⟨⟨rs ++ [r],[]⟩,none,u,y,?_,.error h one,.error g two⟩
        simp only [Journal.length,spent_append,List.length_nil]
        omega
      | some key =>
        have size := (p.growth key).2.2
        have need : v.commitments.size ≤ (p.push key).size + fuel := by omega
        obtain ⟨log,exitCode,out,last,n,left,right⟩ := ih (h.append one) (g.append two) need
        rw [spent_append] at n
        exact ⟨log,exitCode,out,last,by omega,left,right⟩
    · obtain ⟨log,l,r,n,done,_⟩ := h.active.here.pairedExit g.active.here lt
      refine ⟨⟨rs,log⟩,some p,_,_,?_,.complete h done l,.complete g done r⟩
      simp only [Journal.length,n]
      omega

theorem Supply.paired (a : Supply c l v t first) (b : Supply c l v w other)
    (same : stack t = stack w)
    (h : Active c l v t .empty first) (g : Active c l v w .empty other) :
    ∃ log signal out last,
      Journal.length log ≤ v.commitments.size * allowance c v.commitments.size + 1 ∧
      Loop c l v t first log signal out ∧ Loop c l v w other log signal last := by
  obtain ⟨log,signal,out,last,bound,left,right⟩ :=
    finish v.commitments.size a b same (.init h) (.init g) (Nat.le_add_left _ _)
  exact ⟨log,signal,out,last,by simpa [spent] using bound,left,right⟩

#print axioms spent_append
#print axioms Supply.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
