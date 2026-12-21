import Proofs.KzgVerifyCellKzgProofBatch.X86CommitmentRights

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
open Entrance.Rows (Reject)

structure Post (c : Context) (s : Cpu) : Prop where
  branch : Branch c s
  target : canonical (c.base + 2327#64) = true
  report : Edge.Grants c (.reject false) (gated .commitments s)

theorem Visit.finish {w z y : Cpu} {test args body}
    (h : Visit c l v t p s test args body u)
    (g : Visit c l v w p z test args body y)
    (same : stack t = stack w)
    (a : Rights c l v (stack t)) (b : Rights c l v (stack w))
    (left : Post c u) (right : Post c y) :
    (∃ key log, Entrance.Search.Spill.Path c u log (resumed p.keys key u) ∧
      Entrance.Search.Spill.Path c y log (resumed p.keys key y) ∧
      log.length ≤ 51 + 42 * p.size ∧
      Here c l v t (p.push key) (resumed p.keys key u) ∧
      Here c l v w (p.push key) (resumed p.keys key y) ∧
      Keep s (resumed p.keys key u) ∧ Keep z (resumed p.keys key y)) ∨
    (∃ log, Entrance.Rows.Path c u log (Entrance.Rows.rejected false u) ∧
      Entrance.Rows.Path c y log (Entrance.Rows.rejected false y) ∧
      log.length = 4 ∧ Reject c false u ∧ Reject c false y ∧
      reference v = (13,none)) := by
  rcases h.outcomes g left.branch right.branch with ⟨key,first,second⟩ | ⟨first,second,err⟩
  · have one := first.advance a
    have two := second.advance b
    obtain ⟨log,l,r,len,start,next⟩ := one.paired two same
    exact .inl ⟨key,log,l,r,len,start,next,h.keep.trans one.run.effect.2.1,
      g.keep.trans two.run.effect.2.1⟩
  · have one : Reject c false u := ⟨first,left.target,left.report⟩
    have two : Reject c false y := ⟨second,right.target,right.report⟩
    obtain ⟨log,l,r,len⟩ := one.paired two
    exact .inr ⟨log,l,r,len,one,two,err⟩

#print axioms Visit.finish
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
