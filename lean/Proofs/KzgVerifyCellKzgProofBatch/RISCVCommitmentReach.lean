import Proofs.KzgVerifyCellKzgProofBatch.RISCVCommitmentStep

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

variable {start first : CPU} {rs : List Round} {r : Round}

theorem Step.next (h : Step c l v t p s r (some key) u) :
    Active c l v t (p.push key) u ∧ Keep s u := by
  cases h with
  | more _ _ _ k next => exact ⟨next,k⟩

theorem Step.failed (h : Step c l v t p s r none u) :
    reference v = (13,none) ∧ u.reg 10 = 13 ∧
    u.pc = c.base + BitVec.ofNat 64 (Entrance.Blocks.offset .restore) ∧
    u.reg 2 = (stack t).body := by
  cases h with
  | bad visit _ _ failure err =>
    obtain ⟨code,pc,sp,_⟩ := failure.effect
    exact ⟨err,code,pc,sp.trans visit.returned⟩

inductive Reach (c : Context) (l : Layout) (v : Input) (t first : CPU) :
    List Round → Prefix → CPU → Prop where
  | init (a : Active c l v t .empty first) : Reach c l v t first [] .empty first
  | append {rs p s r key u} (prev : Reach c l v t first rs p s)
      (step : Step c l v t p s r (some key) u) :
      Reach c l v t first (rs ++ [r]) (p.push key) u

theorem Reach.active (h : Reach c l v t first rs p s) : Active c l v t p s := by
  cases h with
  | init a => exact a
  | append _ step => exact step.next.1

theorem Reach.keep (h : Reach c l v t first rs p s) : Keep first s := by
  induction h with
  | init => unfold Keep; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | append _ step ih => exact ih.trans step.next.2

theorem Reach.count (h : Reach c l v t first rs p s) : rs.length = p.size := by
  induction h with
  | init => rfl
  | @append rs p s r key u prev step ih =>
    rw [List.length_append,ih,(p.growth key).2.2]
    rfl

structure Board (c : Context) (l : Layout) (v : Input) (p : Prefix) (s : CPU) where
  env : MemorySchedule (scopeAt (target c.base) (launch (keyRow l v p) c (tested .commitments s))).protected
  machine : Machine
  board : ScalarBoard machine
  agree : StateAgrees machine (launch (keyRow l v p) c (tested .commitments s))

structure Supply (c : Context) (l : Layout) (v : Input) (t first : CPU) : Prop where
  entry : ∀ {rs p s}, Reach c l v t first rs p s → p.size < v.commitments.size →
    Invoke c l v t p s ∧ Nonempty (Board c l v p s)
  returnSite : ∀ {rs p s env m test args body f u}, Reach c l v t first rs p s →
    Visit c l v t p s env m test args body f u → Post c (after (keyRow l v p) c (tested .commitments s) u)

theorem Supply.step {w z other : CPU}
    (a : Supply c l v t first) (b : Supply c l v w other)
    (h : Reach c l v t first rs p s) (g : Reach c l v w other rs p z)
    (same : stack t = stack w) (lt : p.size < v.commitments.size) :
    ∃ r signal out last, Round.length r ≤ allowance c v.commitments.size ∧
      Step c l v t p s r signal out ∧ Step c l v w p z r signal last := by
  obtain ⟨one,⟨left⟩⟩ := a.entry h lt
  obtain ⟨two,⟨right⟩⟩ := b.entry g lt
  obtain ⟨test,args,body,f,j,u,y,_,l,r⟩ := one.paired two same
    left.env right.env left.board right.board left.agree right.agree
  exact l.step r same h.active.rights g.active.rights (a.returnSite h l) (b.returnSite g r)

#print axioms Step.next
#print axioms Step.failed
#print axioms Reach.keep
#print axioms Reach.count
#print axioms Supply.step
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
