import Proofs.BlsAggregateKeys.Agreement

namespace Crypto.BlsAggregateKeys
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)
open Crypto.BlsG1Double (onCurve)

variable {State Event : Type}

structure LoopModel (State Event : Type) where
  path : State → List Event → State → Prop
  append : ∀ {s t u e f}, path s e t → path t f u → path s (e ++ f) u
  ready : Nat → Keys → G1 Fp → State → Prop
  done : Sum → State → Prop
  nil : ∀ {s p}, done (.ok p) s → path s [] s

namespace LoopModel
variable (a : LoopModel State Event)

def atIndex (i : Nat) (ks : Keys) (p : G1 Fp) (s : State) : Prop :=
  match ks with
  | [] => a.done (.ok p) s
  | k :: tail => a.ready i (k :: tail) p s

def after (i : Nat) (k : BLSPubkey) (tail : Keys) (p : G1 Fp) (s : State) : Prop :=
  match G1.keyValidatePoint k with
  | .error _ => a.done (.error (.invalidPubkey (some i))) s
  | .ok q => a.atIndex (i+1) tail (G1.add p q) s

variable (b : LoopModel State Event)

def PairedRound (bound : Nat) : Prop :=
  ∀ (i : Nat) (k : BLSPubkey) (tail : Keys) (p : G1 Fp) (s t : State), onCurve p →
    a.ready i (k::tail) p s → b.ready i (k::tail) p t →
    ∃ (e : List Event) (x y : State), a.path s e x ∧ b.path t e y ∧ e.length ≤ bound ∧
      a.after i k tail p x ∧ b.after i k tail p y

theorem paired_loop {bound} (step : PairedRound a b bound)
    (ks : Keys) (i : Nat) (p : G1 Fp) (curve : onCurve p) {s t : State}
    (left : a.atIndex i ks p s) (right : b.atIndex i ks p t) :
    ∃ (e : List Event) (x y : State), a.path s e x ∧ b.path t e y ∧
      e.length ≤ ks.length * bound ∧ a.done (loop p i ks) x ∧ b.done (loop p i ks) y := by
  induction ks generalizing i p s t with
  | nil => exact ⟨[],s,t,a.nil (p := p) left,b.nil (p := p) right,Nat.zero_le _,left,right⟩
  | cons k ks ih =>
    obtain ⟨e,x,y,l,r,n,u,v⟩ := step i k ks p s t curve left right
    unfold after at u v
    rw [loop,List.length_cons,Nat.succ_mul]
    cases h : G1.keyValidatePoint k with
    | error j =>
      rw [h] at u v
      exact ⟨e,x,y,l,r,by omega,u,v⟩
    | ok q =>
      rw [h] at u v
      obtain ⟨f,z,w,lf,rf,m,hz,hw⟩ := ih (i+1) (G1.add p q)
        (BlsG1Add.add_on_curve _ _ curve (valid_point k q h).1) u v
      exact ⟨e ++ f,z,w,a.append l lf,b.append r rf,by rw [List.length_append];omega,hz,hw⟩

theorem nonempty {bound} (step : PairedRound a b bound)
    (k : BLSPubkey) (ks : Keys) {s t : State}
    (left : a.ready 0 (k::ks) G1.zero s) (right : b.ready 0 (k::ks) G1.zero t) :
    ∃ (e : List Event) (x y : State), a.path s e x ∧ b.path t e y ∧
      e.length ≤ (k::ks).length * bound ∧ a.done (reference (k::ks)) x ∧ b.done (reference (k::ks)) y := by
  rw [reference_cons]
  exact paired_loop a b step (k::ks) 0 G1.zero (.inl rfl) left right

end LoopModel
end Crypto.BlsAggregateKeys
