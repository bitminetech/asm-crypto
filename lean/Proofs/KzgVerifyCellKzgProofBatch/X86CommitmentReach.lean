import Proofs.KzgVerifyCellKzgProofBatch.X86CommitmentStep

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

open Entrance.Search (Permissions resumed)
open Entrance.Arrays (Keep)
open Crypto.KzgValidateG1.X86_64 (instructionBound)
open Crypto.X86_64 (Event)

variable {start first : Cpu} {rs : List Round} {r : Round}

theorem Step.next (h : Step c l v t p s r (some key) u) :
    Active c l v t (p.push key) u ∧ Keep s u := by
  cases h with
  | more _ _ _ k next => exact ⟨next,k⟩

theorem Step.failed (h : Step c l v t p s r none u) :
    reference v = (13,none) ∧ u.regs.get .rax = 13 ∧
    u.rip = c.base + BitVec.ofNat 64 (Entrance.Blocks.offset .restore) ∧
    u.regs.get .rsp = (stack t).body := by
  cases h with
  | bad visit _ _ failure err =>
    obtain ⟨code,pc,sp,_⟩ := failure.effect
    exact ⟨err,code,pc,sp.trans visit.returned⟩

inductive Reach (c : Context) (l : Layout) (v : Input) (t first : Cpu) :
    List Round → Prefix → Cpu → Prop where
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
  | init => unfold Keep; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | append _ step ih => exact ih.trans step.next.2

theorem Reach.count (h : Reach c l v t first rs p s) : rs.length = p.size := by
  induction h with
  | init => rfl
  | @append rs p s r key u prev step ih =>
    rw [List.length_append,ih,(p.growth key).2.2]
    rfl

structure Supply (c : Context) (l : Layout) (v : Input) (t first : Cpu) : Prop where
  entry : ∀ {rs p s}, Reach c l v t first rs p s → p.size < v.commitments.size →
    Invoke c l v t p s
  returnSite : ∀ {rs p s test args body u}, Reach c l v t first rs p s →
    Visit c l v t p s test args body u → Post c u

theorem Supply.step {w z other : Cpu}
    (a : Supply c l v t first) (b : Supply c l v w other)
    (h : Reach c l v t first rs p s) (g : Reach c l v w other rs p z)
    (same : stack t = stack w) (lt : p.size < v.commitments.size) :
    ∃ r signal out last, Round.length r ≤ allowance c v.commitments.size ∧
      Step c l v t p s r signal out ∧ Step c l v w p z r signal last := by
  obtain ⟨test,args,body,u,y,_,l,r⟩ := (a.entry h lt).paired (b.entry g lt) same
  exact l.step r same h.active.rights g.active.rights (a.returnSite h l) (b.returnSite g r)

#print axioms Step.next
#print axioms Step.failed
#print axioms Reach.keep
#print axioms Reach.count
#print axioms Supply.step
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
