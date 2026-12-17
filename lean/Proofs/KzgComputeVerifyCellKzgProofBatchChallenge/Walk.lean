import Proofs.Baseline

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

/-- Finite paths within the wrapper between calls. Each step starts at
the actual program counter and runs the corresponding decoded block. -/
inductive Walk {B S : Type} (atSite : B → S → Prop) (exec : B → S → S) :
    S → List (B × S) → S → Prop
  | nil (s : S) : Walk atSite exec s [] s
  | cons {b : B} {s out : S} {tail : List (B × S)} (here : atSite b s)
      (next : Walk atSite exec (exec b s) tail out) : Walk atSite exec s ((b,s) :: tail) out

namespace Walk
variable {B S E : Type} {pos : B → S → Prop} {exec : B → S → S}
  {s u v : S} {xs ys : List (B × S)}

theorem one {b : B} (h : pos b s) : Walk pos exec s [(b,s)] (exec b s) :=
  .cons h (.nil _)

theorem append (first : Walk pos exec s xs u) (last : Walk pos exec u ys v) :
    Walk pos exec s (xs ++ ys) v := by
  induction first with
  | nil => exact last
  | cons here _ ih => exact .cons here (ih last)

def trace (events : B → S → List E) (steps : List (B × S)) :=
  steps.flatMap fun pair => events pair.1 pair.2

theorem bounded (events : B → S → List E) (limit : ∀ b s, (events b s).length ≤ 32)
    (steps : List (B × S)) : (trace events steps).length ≤ steps.length * 32 := by
  induction steps with
  | nil => exact Nat.le_refl _
  | cons pair tail ih =>
    simp only [trace,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [Nat.add_comm (tail.length * 32)]
    exact Nat.add_le_add (limit pair.1 pair.2) ih

theorem compose (events : B → S → List E) (path : Walk pos exec s xs u)
    (rel : S → List E → S → Prop) (empty : rel u [] u)
    (each : ∀ b t, (b,t) ∈ xs → pos b t → rel t (events b t) (exec b t))
    (join : ∀ {s t u : S} {a b : List E}, rel s a t → rel t b u → rel s (a ++ b) u) :
    rel s (trace events xs) u := by
  induction path with
  | nil => exact empty
  | cons here _ ih =>
    exact join (each _ _ List.mem_cons_self here)
      (ih empty (fun b t hit => each b t (List.mem_cons_of_mem _ hit)))

#print axioms bounded
#print axioms compose
end Walk
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
