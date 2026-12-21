import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchTransfer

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
open Entrance.Rows (Reject)

structure Post (c : Context) (s : CPU) : Prop where
  branch : Branch c s

theorem Visit.finish {w z y : CPU} {env m test args body f envT n j}
    (h : Visit c l v t p s env m test args body f u)
    (g : Visit c l v w p z envT n test args body j y)
    (same : stack t = stack w)
    (a : Permissions l v (stack t) s.mem) (b : Permissions l v (stack w) z.mem)
    (left : Post c (after (keyRow l v p) c (tested .commitments s) u)) (right : Post c (after (keyRow l v p) c (tested .commitments z) y)) :
    (∃ key log, Entrance.Blocks.Path c (after (keyRow l v p) c (tested .commitments s) u) log (resumed p.keys key (after (keyRow l v p) c (tested .commitments s) u)) ∧
      Entrance.Blocks.Path c (after (keyRow l v p) c (tested .commitments z) y) log (resumed p.keys key (after (keyRow l v p) c (tested .commitments z) y)) ∧
      log.length ≤ 69 + 64 * p.size ∧
      Here c l v t (p.push key) (resumed p.keys key (after (keyRow l v p) c (tested .commitments s) u)) ∧
      Here c l v w (p.push key) (resumed p.keys key (after (keyRow l v p) c (tested .commitments z) y)) ∧
      Keep s (resumed p.keys key (after (keyRow l v p) c (tested .commitments s) u)) ∧ Keep z (resumed p.keys key (after (keyRow l v p) c (tested .commitments z) y)) ∧
      Permissions l v (stack t) (resumed p.keys key (after (keyRow l v p) c (tested .commitments s) u)).mem ∧
      Permissions l v (stack w) (resumed p.keys key (after (keyRow l v p) c (tested .commitments z) y)).mem) ∨
    (∃ log, Entrance.Blocks.Path c (after (keyRow l v p) c (tested .commitments s) u) log (Entrance.Rows.rejected false (after (keyRow l v p) c (tested .commitments s) u)) ∧
      Entrance.Blocks.Path c (after (keyRow l v p) c (tested .commitments z) y) log (Entrance.Rows.rejected false (after (keyRow l v p) c (tested .commitments z) y)) ∧
      log.length = 3 ∧ Reject c false (after (keyRow l v p) c (tested .commitments s) u) ∧ Reject c false (after (keyRow l v p) c (tested .commitments z) y) ∧
      reference v = (13,none)) := by
  rcases h.outcomes g left.branch right.branch with ⟨key,first,second⟩ | ⟨first,second,err⟩
  · have one := first.advance (h.permissions a)
    have two := second.advance (g.permissions b)
    obtain ⟨log,l,r,len,start,next⟩ := one.paired two same
    exact .inl ⟨key,log,l,r,len,start,next,h.keep.trans one.run.effect.2.1,
      g.keep.trans two.run.effect.2.1,one.run.permissions (h.permissions a),two.run.permissions (g.permissions b)⟩
  · have one : Reject c false (after (keyRow l v p) c (tested .commitments s) u) := ⟨first⟩
    have two : Reject c false (after (keyRow l v p) c (tested .commitments z) y) := ⟨second⟩
    obtain ⟨log,l,r,len⟩ := one.paired two
    exact .inr ⟨log,l,r,len,one,two,err⟩

#print axioms Visit.finish
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
