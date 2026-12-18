import Proofs.BlsAggregate.Agreement

set_option autoImplicit false
namespace Crypto.BlsAggregate
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

variable {State Event : Type}

structure LoopModel (State Event : Type) where
  path : State → List Event → State → Prop
  append : ∀ {s t u e f}, path s e t → path t f u → path s (e ++ f) u
  ready : Nat → Signatures → G2 → State → Prop
  done : Sum → State → Prop
  nil : ∀ {s p}, done (.ok p) s → path s [] s

namespace LoopModel
variable (a : LoopModel State Event)

def atIndex (i : Nat) (ks : Signatures) (p : G2) (s : State) : Prop :=
  match ks with
  | [] => a.done (.ok p) s
  | k :: tail => a.ready i (k :: tail) p s

def after (i : Nat) (k : BLSSignature) (tail : Signatures) (p : G2) (s : State) : Prop :=
  match G2.uncompress k with
  | .error e => a.done (.error e) s
  | .ok q => a.atIndex (i+1) tail (G1.add p q) s

variable (b : LoopModel State Event)

def PairedRound (bound : Nat) : Prop :=
  ∀ (i : Nat) (k : BLSSignature) (tail : Signatures) (p : G2) (s t : State),
    a.ready i (k::tail) p s → b.ready i (k::tail) p t →
    ∃ (e : List Event) (x y : State), a.path s e x ∧ b.path t e y ∧ e.length ≤ bound ∧
      a.after i k tail p x ∧ b.after i k tail p y

theorem paired_loop {bound} (step : PairedRound a b bound)
    (ks : Signatures) (i : Nat) (p : G2) {s t : State}
    (left : a.atIndex i ks p s) (right : b.atIndex i ks p t) :
    ∃ (e : List Event) (x y : State), a.path s e x ∧ b.path t e y ∧
      e.length ≤ ks.length * bound ∧ a.done (loop p ks) x ∧ b.done (loop p ks) y := by
  induction ks generalizing i p s t with
  | nil => exact ⟨[],s,t,a.nil (p := p) left,b.nil (p := p) right,Nat.zero_le _,left,right⟩
  | cons k ks ih =>
    obtain ⟨e,x,y,l,r,n,u,v⟩ := step i k ks p s t left right
    unfold after at u v
    rw [loop,List.length_cons,Nat.succ_mul]
    cases h : G2.uncompress k with
    | error j =>
      rw [h] at u v
      exact ⟨e,x,y,l,r,by omega,u,v⟩
    | ok q =>
      rw [h] at u v
      obtain ⟨f,z,w,lf,rf,m,hz,hw⟩ := ih (i+1) (G1.add p q)
        u v
      exact ⟨e ++ f,z,w,a.append l lf,b.append r rf,by rw [List.length_append];omega,hz,hw⟩

theorem nonempty {bound} (step : PairedRound a b bound)
    (k : BLSSignature) (ks : Signatures) {s t : State}
    (left : a.ready 0 (k::ks) G1.zero s) (right : b.ready 0 (k::ks) G1.zero t) :
    ∃ (e : List Event) (x y : State), a.path s e x ∧ b.path t e y ∧
      e.length ≤ (k::ks).length * bound ∧ a.done (loop G1.zero (k::ks)) x ∧ b.done (loop G1.zero (k::ks)) y := by
  exact paired_loop a b step (k::ks) 0 G1.zero left right

end LoopModel

#print axioms LoopModel.paired_loop
#print axioms LoopModel.nonempty

end Crypto.BlsAggregate
