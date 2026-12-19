import Proofs.BlsMillerLoop.Stack
import Proofs.BlsMillerDouble.Native
import Proofs.BlsMillerAdd.Native

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open Crypto.BlsMiller (Layout Inputs owned)
open Crypto.BlsG2Double (pointValue)
open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)

structure Pending (b : Buffers) (m : Arm64.Memory) (add : Bool)
    (left right : List Row) (r : Row) (f : Fp12) : Prop where
  rows : Rows m b.pairs (left.map (advance add) ++ advance add r :: right)
  acc : Acc m b.f (sweep add left f)
  coeff : HasLine m b.work (step add r)

variable {b : Buffers} {m n t out : Arm64.Memory} {add : Bool} {left right : List Row}
  {r : Row} {f : Fp12} {l : Layout} {stack : Region} {own : Nat}

theorem Walk.inputs (h : Walk b m add left (r :: right) f) (a : AtRow b left.length l) :
    Inputs l m := h.focus.inputs a.state a.scalar a.affine

theorem Walk.after_double (h : Walk b m false left (r :: right) f)
    (a : AtRow b left.length l) (frame : Frame b stack) (incl : Within (l.stack own) stack)
    (point : pointValue n l.t = (BlsMillerDouble.result l m).point)
    (line : pointValue n l.line = (BlsMillerDouble.result l m).line)
    (kept : ∀ p, ¬owned l own p → n.cells p = m.cells p) :
    Pending b n false left right r f := by
  have value : BlsMillerDouble.result l m = (step false r).native := by
    rw [BlsMillerDouble.result,a.state,a.scalar]
    exact h.focus.double
  rw [a.state,value] at point
  rw [a.line,value] at line
  obtain ⟨outside,same⟩ := a.frame frame incl kept
  obtain ⟨rows,acc,coeff⟩ := h.line_result frame.buffers outside same point line
  exact ⟨rows,acc,coeff⟩

theorem Walk.after_add (h : Walk b m true left (r :: right) f)
    (a : AtRow b left.length l) (kind : l.addition = true)
    (frame : Frame b stack) (incl : Within (l.stack own) stack)
    (point : pointValue n l.t = (BlsMillerAdd.result l m).point)
    (line : pointValue n l.line = (BlsMillerAdd.result l m).line)
    (kept : ∀ p, ¬owned l own p → n.cells p = m.cells p) :
    Pending b n true left right r f := by
  have value : BlsMillerAdd.result l m = (step true r).native := by
    rw [BlsMillerAdd.result,a.state,a.affine kind,a.scalar]
    exact h.focus.add
  rw [a.state,value] at point
  rw [a.line,value] at line
  obtain ⟨outside,same⟩ := a.frame frame incl kept
  obtain ⟨rows,acc,coeff⟩ := h.line_result frame.buffers outside same point line
  exact ⟨rows,acc,coeff⟩

theorem Pending.keep (p : Pending b m add left right r f) (v : b.Valid)
    (len : left.length + (right.length + 1) = b.count) (entries : Unchanged m n b.entries)
    (result : Unchanged m n b.output) (line : Unchanged m n (source b.work)) :
    Pending b n add left right r f := by
  refine ⟨p.rows.keep ?_ ?_,p.acc.keep v.output result,p.coeff.keep v.line line⟩
  · rw [List.length_append,List.length_map,List.length_cons,len];exact v.entries
  · rw [List.length_append,List.length_map,List.length_cons,len];exact entries

theorem Pending.canonical (p : Pending b m add left right r f) :
    BlsFp12MulLineStandard.canonicalInputs (operands m b.f b.work) := p.acc.operands_valid p.coeff

theorem Pending.next (p : Pending b n add left right r f)
    (h : Walk b m add left (r :: right) f) (v : b.Valid)
    (kept : Unchanged n out b.entries)
    (result : BlsFp12Mul.values t b.temp = BlsFp12MulLineStandard.reference (operands n b.f b.work))
    (copy : BlsMiller.Copied t out b.temp b.f 72) : Walk b out add (left ++ [r]) right f :=
  h.multiply v p.rows p.acc p.coeff kept result copy

#print axioms Walk.inputs
#print axioms Walk.after_double
#print axioms Walk.after_add
#print axioms Pending.keep
#print axioms Pending.canonical
#print axioms Pending.next

end Crypto.BlsMillerLoop
