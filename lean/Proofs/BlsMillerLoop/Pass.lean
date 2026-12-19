import Proofs.BlsMillerLoop.Product

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

structure State where
  rows : List Row
  acc : Fp12

def start (xs : List Pair) : State := ⟨xs.map init,Fp12.one⟩

def sweep (add : Bool) (rs : List Row) (f : Fp12) : Fp12 :=
  rs.foldl (fun a r => a * line add r) f

def pass (add : Bool) (s : State) : State :=
  ⟨s.rows.map (advance add),sweep add s.rows s.acc⟩

def process (i : Nat) (s : State) : State :=
  let d := pass false s
  if bit i then pass true d else d

def setAcc (s : State) (f : Fp12) : State := ⟨s.rows, f⟩

def square (s : State) : State := setAcc s s.acc.square

def run (n : Nat) : State → State :=
  Nat.rec (motive := fun _ => State → State) id (fun i recFn s => recFn (process i (square s))) n

theorem run_step (i : Nat) (s : State) : run (i+1) s = run i (process i (square s)) := rfl

theorem run_zero (s : State) : run 0 s = s := rfl

theorem run_induction (P : Nat → State → State → Prop)
    (base : ∀ s, P 0 s s)
    (step : ∀ n s t, P n (process n (square s)) t → P (n+1) s t)
    (n : Nat) (s : State) : P n s (run n s) := by
  induction n generalizing s with
  | zero => rw [run_zero];exact base s
  | succ n ih => rw [run_step];exact step n s _ (ih _)

/-- The first square is skipped by all three implementations. -/
def evaluate (xs : List Pair) : State := run 62 (process 62 (start xs))

theorem sweep_product (add : Bool) (rs : List Row) (f : Fp12) :
    sweep add rs f = f * product (line add) rs := by
  unfold sweep
  induction rs generalizing f with
  | nil => rw [List.foldl_nil,product,mul_one]
  | cons r rs ih => rw [List.foldl_cons,ih,product,mul_assoc]

theorem sweep_split (add : Bool) (xs ys : List Row) (f : Fp12) :
    sweep add (xs ++ ys) f = sweep add ys (sweep add xs f) := List.foldl_append

theorem split_lines {i : Nat} (h : bit i = true) (rs : List Row) :
    product (factor i) rs =
      product (line false) rs * product (line true) (rs.map (advance false)) := by
  induction rs with
  | nil => rw [List.map_nil,product,product,product,mul_one]
  | cons r rs ih =>
    rw [List.map_cons,product,product,product,ih,factor,h,if_pos rfl,mul_mul_mul_comm]

theorem process_result (i : Nat) (s : State) :
    process i s = ⟨s.rows.map (next i),s.acc * product (factor i) s.rows⟩ := by
  cases h : bit i with
  | false =>
    have n : next i = advance false := by funext r;simp only [next,h,Bool.false_eq_true,if_false]
    have a : factor i = line false := by funext r;simp only [factor,h,Bool.false_eq_true,if_false]
    simp only [process,h,Bool.false_eq_true,if_false,n,a,pass,sweep_product]
  | true =>
    have n : next i = advance true ∘ advance false := by funext r;simp only [next,h,if_true,Function.comp_apply]
    simp only [process,h,if_true,pass,List.map_map,sweep_product,mul_assoc,n,split_lines h]

theorem conservation {α : Type} (g : Nat → State → α)
    (h : ∀ i s, g i (process i (square s)) = g (i+1) s)
    (i : Nat) (s : State) : g 0 (run i s) = g i s :=
  run_induction (fun k v t => g 0 t = g k v) (fun _ => rfl)
    (fun k v _ ih => ih.trans (h k v)) i s

def rest (i : Nat) (s : State) := remaining i s.rows s.acc

theorem setAcc_rows (s : State) (f : Fp12) : (setAcc s f).rows = s.rows := rfl

theorem square_rows (s : State) : (square s).rows = s.rows := setAcc_rows s s.acc.square

theorem square_acc (s : State) : (square s).acc = s.acc.square := rfl

theorem rest_step_aux (i : Nat) (s v : State) (hr : v.rows = s.rows) (hf : v.acc = s.acc.square) :
    rest i (process i v) = rest (i+1) s := by
  rw [process_result,hr,hf]
  exact (remaining_succ i s.rows s.acc).symm

theorem rest_step (i : Nat) (s : State) : rest i (process i (square s)) = rest (i+1) s :=
  rest_step_aux i s (square s) (square_rows s) (square_acc s)

theorem rest_zero (s : State) : rest 0 s = s.acc := remaining_zero _ _

theorem run_result (i : Nat) (s : State) : (run i s).acc = remaining i s.rows s.acc :=
  (rest_zero (run i s)).symm.trans (conservation rest rest_step i s)

theorem first (xs : List Pair) : square (start xs) = start xs := by
  simp only [square,setAcc,start,Fp12.square_eq,Fp12.one_eq_one,mul_one]

theorem ethlib (xs : List Pair) : (evaluate xs).acc = reference xs := by
  have h := run_result 63 (start xs)
  rw [show 63 = Nat.succ 62 by rfl,run_step,first] at h
  exact h.trans (start_value xs)

theorem process_length (i : Nat) (s : State) : (process i s).rows.length = s.rows.length := by
  rw [process_result,List.length_map]

theorem process_inputs (i : Nat) (s : State) :
    (process i s).rows.map Row.input = s.rows.map Row.input := by
  have eq : Row.input ∘ next i = Row.input := by
    funext r
    unfold next
    split <;> rfl
  rw [process_result,List.map_map,eq]

def inputs (_ : Nat) (s : State) := s.rows.map Row.input

theorem inputs_step_aux (i : Nat) (s v : State) (hr : v.rows = s.rows) :
    inputs i (process i v) = inputs (i+1) s :=
  (process_inputs i v).trans (congrArg (List.map Row.input) hr)

theorem inputs_step (i : Nat) (s : State) : inputs i (process i (square s)) = inputs (i+1) s :=
  inputs_step_aux i s (square s) (square_rows s)

theorem run_inputs (i : Nat) (s : State) :
    (run i s).rows.map Row.input = s.rows.map Row.input := conservation inputs inputs_step i s

theorem preserved (xs : List Pair) : (evaluate xs).rows.map Row.input = xs := by
  rw [evaluate,run_inputs,process_inputs,start,List.map_map]
  exact List.map_id xs

#print axioms run_step
#print axioms run_zero
#print axioms run_induction
#print axioms sweep_product
#print axioms sweep_split
#print axioms split_lines
#print axioms process_result
#print axioms conservation
#print axioms setAcc_rows
#print axioms square_rows
#print axioms square_acc
#print axioms rest_step_aux
#print axioms rest_step
#print axioms rest_zero
#print axioms run_result
#print axioms first
#print axioms ethlib
#print axioms process_length
#print axioms process_inputs
#print axioms inputs_step_aux
#print axioms inputs_step
#print axioms run_inputs
#print axioms preserved

end Crypto.BlsMillerLoop
