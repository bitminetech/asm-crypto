import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchTransfer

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

open Entrance.Search (Permissions resumed)
open Entrance.Arrays (Keep)
open Entrance.Rows (Reject)

structure Post (c : Context) (s : State) : Prop where
  branch : Branch c s

theorem Visit.aligned {test args body} (h : Visit c l v t p s test args body u) : u.spAligned = true := by
  have align := h.invoke.args.reads.1
  simp only [State.spAligned,h.segment.sp] at *
  exact align

theorem Visit.finish {w z y : State} {test args body}
    (h : Visit c l v t p s test args body u)
    (g : Visit c l v w p z test args body y)
    (same : stack t = stack w)
    (a : Permissions l v (stack t) s.mem) (b : Permissions l v (stack w) z.mem)
    (left : Post c u) (right : Post c y) :
    (∃ key log, Entrance.Blocks.Path c u log (resumed p.keys key u) ∧
      Entrance.Blocks.Path c y log (resumed p.keys key y) ∧
      log.length ≤ 36 + 33 * p.size ∧
      Here c l v t (p.push key) (resumed p.keys key u) ∧
      Here c l v w (p.push key) (resumed p.keys key y) ∧
      Keep s (resumed p.keys key u) ∧ Keep z (resumed p.keys key y) ∧
      Permissions l v (stack t) (resumed p.keys key u).mem ∧
      Permissions l v (stack w) (resumed p.keys key y).mem) ∨
    (∃ log, Entrance.Blocks.Path c u log (Entrance.Rows.rejected false u) ∧
      Entrance.Blocks.Path c y log (Entrance.Rows.rejected false y) ∧
      log.length = 3 ∧ Reject c false u ∧ Reject c false y ∧
      reference v = (13,none)) := by
  rcases h.outcomes g left.branch right.branch with ⟨key,first,second⟩ | ⟨first,second,err⟩
  · have one := first.advance (h.permissions a) h.aligned
    have two := second.advance (g.permissions b) g.aligned
    obtain ⟨log,l,r,len,start,next⟩ := one.paired two same
    exact .inl ⟨key,log,l,r,len,start,next,h.keep.trans one.run.effect.2.1,
      g.keep.trans two.run.effect.2.1,one.run.permissions (h.permissions a),two.run.permissions (g.permissions b)⟩
  · have one : Reject c false u := ⟨first⟩
    have two : Reject c false y := ⟨second⟩
    obtain ⟨log,l,r,len⟩ := one.paired two
      (h.returned.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.returned.symm))
    exact .inr ⟨log,l,r,len,one,two,err⟩

#print axioms Visit.finish
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Commitments
