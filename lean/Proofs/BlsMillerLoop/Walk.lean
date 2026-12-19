import Proofs.BlsMillerLoop.Buffers

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open Crypto.BlsMiller (Copied)
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsFp12Mul (values)

/-- A pass visits a growing prefix in increasing address order. The carried
    product includes exactly the lines for that prefix. -/
def cursor (add : Bool) (left right : List Row) (f : Fp12) : State :=
  ⟨left.map (advance add) ++ right,sweep add left f⟩

def Walk (b : Buffers) (m : Arm64.Memory) (add : Bool) (left right : List Row) (f : Fp12) :=
  Holds b m (cursor add left right f)

variable {m n t : Arm64.Memory} {b : Buffers} {add : Bool} {left right : List Row}
  {r : Row} {f : Fp12}

theorem Holds.walk {s : State} (h : Holds b m s) (add : Bool) : Walk b m add [] s.rows s.acc := h

theorem Walk.complete (h : Walk b m add left [] f) : Holds b m (pass add ⟨left,f⟩) := by
  simpa only [Walk,cursor,List.append_nil,pass] using h

theorem Walk.length (h : Walk b m add left right f) : left.length + right.length = b.count := by
  simpa only [cursor,List.length_append,List.length_map] using h.count

theorem Walk.position (h : Walk b m add left (r::right) f) : left.length < b.count := by
  have k := h.length
  rw [List.length_cons] at k
  omega

theorem Walk.focus (h : Walk b m add left (r::right) f) :
    Stored m (b.row left.length) r := by
  have here := Rows.focus (left := left.map (advance add)) (right := right) (r := r) h.rows
  rw [List.length_map] at here
  exact here

theorem cursor_next (add : Bool) (left right : List Row) (r : Row) (f : Fp12) :
    cursor add (left ++ [r]) right f =
      ⟨left.map (advance add) ++ advance add r :: right,sweep add left f * line add r⟩ := by
  simp only [cursor,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
    List.cons_append,List.nil_append,sweep_split]
  rfl

theorem Walk.line_result (h : Walk b m add left (r::right) f) (v : b.Valid)
    (apart : OutsideRow m n b.pairs b.count left.length)
    (keep : Unchanged m n b.output)
    (point : pointValue n (b.row left.length + 288#64) = (step add r).native.point)
    (coeff : pointValue n b.work = (step add r).native.line) :
    Rows n b.pairs (left.map (advance add) ++ advance add r :: right) ∧
      Acc n b.f (sweep add left f) ∧ HasLine n b.work (step add r) := by
  have pair := (apart.same v.entries h.position).pair (source_valid (v.record_at h.position))
  obtain ⟨stored, has⟩ := h.focus.advance_with pair point coeff
  refine ⟨Rows.replace (r := r) h.rows ?_ ?_ ?_,h.acc.keep v.output keep,has⟩
  · rw [List.length_map,← List.length_cons (a := r),h.length];exact v.entries
  · rw [List.length_map,← List.length_cons (a := r),h.length];exact apart
  · rw [List.length_map];exact stored

theorem Walk.multiply (h : Walk b m add left (r::right) f) (v : b.Valid)
    (rows : Rows n b.pairs (left.map (advance add) ++ advance add r :: right))
    (acc : Acc n b.f (sweep add left f)) (l : HasLine n b.work (step add r))
    {out : Arm64.Memory} (frame : Unchanged n out b.entries)
    (result : values t b.temp = BlsFp12MulLineStandard.reference (operands n b.f b.work))
    (copy : Copied t out b.temp b.f 72) : Walk b out add (left ++ [r]) right f := by
  have len : (left.map (advance add) ++ advance add r :: right).length = b.count := by
    simpa only [List.length_append,List.length_map,List.length_cons] using h.length
  rw [Walk,cursor_next]
  refine ⟨len,rows.keep ?_ ?_,acc.multiplied l result copy⟩
  · rw [len];exact v.entries
  · rw [len];exact frame

#print axioms Holds.walk
#print axioms Walk.complete
#print axioms Walk.length
#print axioms Walk.position
#print axioms Walk.focus
#print axioms cursor_next
#print axioms Walk.line_result
#print axioms Walk.multiply

end Crypto.BlsMillerLoop
