import Proofs.KzgVerifyCellKzgProofBatch.RISCVProofStep

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Proofs
open Entrance.Blocks (Context Installed Path)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof validateKzgG1Point)
open ProofRows (Checked row)
open Validate (Start Segment target launch after)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.KzgValidateG1.RISCV64 (instructionBound scopeAt Event)
open Crypto.BlsMillerLoop (Stack)
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.RISCV64.SailPort

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {y : KZGProof}

structure Board (c : Context) (l : Layout) (v : Input) (ps : List KZGProof) (s : CPU) where
  env : MemorySchedule (scopeAt (target c.base) (launch (row l v ps.length) c (tested .proofs s))).protected
  machine : Machine
  board : ScalarBoard machine
  agree : StateAgrees machine (launch (row l v ps.length) c (tested .proofs s))

abbrev Reach (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix) (ys : List CosetEvals) :=
  (traversal c l v t p ys).Reach
abbrev Run (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix) (ys : List CosetEvals) :=
  (traversal c l v t p ys).Run v.commitments.size

structure Supply (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix) (ys : List CosetEvals) (first : CPU) : Prop where
  entry : ∀ {rs ps s}, Reach c l v t p ys first rs ps s → ps.length < v.commitments.size →
    Invoke c l v t p ys ps s ∧ Nonempty (Board c l v ps s)
  returnSite : ∀ {rs ps s env m test args body f u}, Reach c l v t p ys first rs ps s →
    Visit c l v t p ys ps s env m test args body f u → Post c t (after (row l v ps.length) c (tested .proofs s) u)

variable {first other : CPU} {rs : List Trace}

theorem keep (h : Reach c l v t p ys first rs ps s) : Entrance.Arrays.Keep first s := by
  induction h with
  | start => unfold Entrance.Arrays.Keep; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | append _ step _ ih => exact ih.trans (Step.next step).2

theorem Supply.rule (a : Supply c l v t p ys first) (b : Supply c l v w p ys other)
    (same : stack t = stack w) :
    ValidationLoop.Pair (traversal c l v t p ys) (traversal c l v w p ys) first other
      v.commitments.size (allowance c) := by
  constructor
  · intro rs ps s z h g lt
    obtain ⟨one,⟨board⟩⟩ := a.entry h lt
    obtain ⟨two,⟨machine⟩⟩ := b.entry g lt
    obtain ⟨test,args,body,f,j,u,q,_,left,right⟩ := one.paired two same board.env machine.env
      board.board machine.board board.agree machine.agree
    obtain ⟨r,signal,out,last,len,l,m⟩ := left.step right (a.returnSite h left) (b.returnSite g right)
    refine ⟨r,signal,out,last,len,l,m,?_⟩
    intro y eq
    subst signal
    exact ⟨l.next.1,m.next.1⟩
  · intro rs ps s z h g ge
    have left : Here c l v t p ys ps s := h.here
    have right : Here c l v w p ys ps z := g.here
    obtain ⟨log,l,r,len⟩ := left.cursor.paired right.cursor
    exact ⟨log,_,_,by omega,(left.done ge).1,⟨l,rfl⟩,⟨r,rfl⟩⟩

theorem Supply.paired (a : Supply c l v t p ys first) (b : Supply c l v w p ys other)
    (same : stack t = stack w)
    (h : Here c l v t p ys [] first) (g : Here c l v w p ys [] other) :
    ∃ log code out last, ValidationLog.length log ≤ v.commitments.size * allowance c + 3 ∧
      Run c l v t p ys first log code out ∧ Run c l v w p ys other log code last :=
  (a.rule b same).paired h g

#print axioms keep
#print axioms Supply.rule
#print axioms Supply.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Proofs
