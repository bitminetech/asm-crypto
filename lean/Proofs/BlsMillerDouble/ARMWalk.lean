import Proofs.BlsMillerDouble.ARMSite

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 1550000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMiller (Stage Layout Walk)
open Crypto.BlsMiller.ARM64 (Path Trace count)
open Crypto.Poly1305 (Word)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Arm64 (State)

def lengthOf : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,_) :: tail => (arguments stage).length + 1 + count stage.op + lengthOf tail

variable {base : Word} {s out : State} {l : Layout} {own off : Nat}
  {plan : List (Stage × Nat)} {es : Trace}

structure Sequence (base : Word) (plan : List (Stage × Nat)) (s : State)
    (es : Trace) (out : State) : Prop where
  path : Path false base s es out
  count : es.length = lengthOf plan
  frame : RegisterFrame keepPlatform s out

theorem sequence_of (w : Walk (machine base l own) plan off s es out) :
    Sequence base plan s es out := by
  induction w with
  | nil ready =>
    change Ready base l own _ _ at ready
    exact ⟨.nil _ ready.live,rfl,.refl _ _⟩
  | @cons stage off site tail a b c first rest _ _ step _ ih =>
    change Site base l own stage site a first b at step
    refine ⟨step.path.append ih.path,?_,step.frame.trans ih.frame⟩
    obtain ⟨_,_,p,q,rfl⟩ := step.record
    rw [List.length_append,ih.count,List.length_append,p.length,q.length,lengthOf]

theorem walk_public {t final : State} {fs : Trace}
    (one : Walk (machine base l own) plan off s es out)
    (two : Walk (machine base l own) plan off t fs final) : es = fs := by
  induction one generalizing t fs final with
  | nil => cases two; rfl
  | @cons stage off site tail a b c first rest ready _ step _ ih =>
    cases two with
    | @cons _ _ _ _ _ y _ front last next _ step' more =>
      change Ready base l own a off at ready
      change Ready base l own t off at next
      change Site base l own stage site a first b at step
      change Site base l own stage site t front y at step'
      obtain ⟨_,_,p,q,rfl⟩ := step.record
      obtain ⟨_,_,p',q',rfl⟩ := step'.record
      rw [Prelude.public ready next p p',q.public q' (step.link.trans step'.link.symm),ih more]

#print axioms sequence_of
#print axioms walk_public

end Crypto.BlsMillerDouble.ARM64
