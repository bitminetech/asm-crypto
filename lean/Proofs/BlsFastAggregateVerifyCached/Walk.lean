import Proofs.BlsFastAggregateVerifyCached.Agreement

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsG1Double (onCurve)
open Crypto.BlsKeyCacheFill (fill checked Entry ethlib_success ethlib_reject)
open EthLib.Cryptography.Bls (Fp G1)
open Crypto.BlsG1Uncompress (encodePoint)

variable {keys : KeyTable} {count i : Nat} {indices : List Nat} {a b : Cache}

/-- Empty entries skip the key comparison. On the other paths the two runs
    must agree on whether the stored key matches. No coordinates are compared. -/
def SameHits (keys : KeyTable) (count : Nat) (indices : List Nat) (a b : Cache) :=
  ∀ i ∈ indices, i < count →
    ((a i).status = 0#64 ↔ (b i).status = 0#64) ∧ ((a i).hit (keys i) ↔ (b i).hit (keys i))

theorem SameHits.of_public
    (tags : ∀ i ∈ indices, i < count → (a i).status = (b i).status)
    (stored : ∀ i ∈ indices, i < count → (a i).status ≠ 0#64 → (a i).key = (b i).key) :
    SameHits keys count indices a b := by
  intro i mem bound
  have eq := tags i mem bound
  refine ⟨by rw [eq],?_⟩
  by_cases empty : (a i).status = 0#64
  · simp [BlsKeyCacheFill.Entry.hit,← eq,empty]
  · rw [BlsKeyCacheFill.Entry.hit,BlsKeyCacheFill.Entry.hit,eq,stored _ mem bound empty]

theorem SameHits.next (h : SameHits keys count (i :: indices) a b) :
    SameHits keys count indices (updated keys a i) (updated keys b i) := by
  intro j mem bound
  by_cases eq : j = i
  · subst j
    rw [updated_same,updated_same]
    have e := h i List.mem_cons_self bound
    unfold fill
    by_cases t : (a i).hit (keys i)
    · rw [if_pos t,if_pos (e.2.mp t)]
      exact e
    rw [if_neg t,if_neg (mt e.2.mpr t)]
    have left := BlsKeyCacheFill.checked_hit (keys i) (a i)
    have right := BlsKeyCacheFill.checked_hit (keys i) (b i)
    exact ⟨iff_of_false left.1 right.1,iff_of_true left right⟩
  rw [updated_other eq,updated_other eq]
  exact h j (List.mem_cons_of_mem i mem) bound

theorem entry_ok (h : ValidCache count a) (lt : i < count) {q : G1 Fp}
    (ok : G1.keyValidatePoint (keys i) = .ok q) :
    updated keys a i i = ⟨1,keys i,(encodePoint q).x,(encodePoint q).y⟩ :=
  (updated_same keys a i).trans (ethlib_success (h _ lt) ok)

theorem entry_bad (h : ValidCache count a) (lt : i < count) {e}
    (bad : G1.keyValidatePoint (keys i) = .error e) :
    updated keys a i i = ⟨2,keys i,(a i).x,(a i).y⟩ :=
  (updated_same keys a i).trans (ethlib_reject (h _ lt) bad)

theorem cached_add (h : ValidCache count a) (lt : i < count) {q : G1 Fp}
    (ok : G1.keyValidatePoint (keys i) = .ok q) (p : G1 Fp) :
    let entry := updated keys a i i
    BlsG1AddAffine.reference (encodePoint p) ⟨entry.x,entry.y⟩ =
      BlsG1Double.coordinates (p.add q) := by
  rw [entry_ok h lt ok]
  exact BlsAggregateKeys.mixed p _ q ok

structure Walk (State Event : Type) where
  path : State → List Event → State → Prop
  append : ∀ {s t u e f}, path s e t → path t f u → path s (e ++ f) u
  ready : Nat → List Nat → G1 Fp → Cache → State → Prop
  done : Option (G1 Fp) → Cache → State → Prop
  nil : ∀ {s p c}, done (some p) c s → path s [] s

namespace Walk
variable {State Event : Type} (l r : Walk State Event)

def atIndex (n : Nat) (p : G1 Fp) (c : Cache) (rest : List Nat) (s : State) : Prop :=
  match rest with
  | [] => l.done (some p) c s
  | i :: tail => l.ready n (i :: tail) p c s

def after (keys : KeyTable) (count n i : Nat) (p : G1 Fp) (c : Cache) (tail : List Nat)
    (s : State) : Prop :=
  if i < count then
    match G1.keyValidatePoint (keys i) with
    | .ok q => l.atIndex (n+1) (p.add q) (updated keys c i) tail s
    | .error _ => l.done none (updated keys c i) s
  else l.done none c s

def PairedRound (keys : KeyTable) (count bound : Nat) : Prop :=
  ∀ (n i : Nat) (tail : List Nat) (p : G1 Fp) (c d : Cache) (s t : State), onCurve p →
    ValidCache count c → ValidCache count d → SameHits keys count (i :: tail) c d →
    l.ready n (i :: tail) p c s → r.ready n (i :: tail) p d t →
    ∃ e x y, l.path s e x ∧ r.path t e y ∧ e.length ≤ bound ∧
      l.after keys count n i p c tail x ∧ r.after keys count n i p d tail y

theorem paired_loop {bound : Nat} (step : PairedRound l r keys count bound)
    (rest : List Nat) (n : Nat) (p : G1 Fp) (hp : onCurve p)
    {s t : State} (va : ValidCache count a) (vb : ValidCache count b)
    (same : SameHits keys count rest a b)
    (left : l.atIndex n p a rest s) (right : r.atIndex n p b rest t) :
    ∃ e x y, l.path s e x ∧ r.path t e y ∧ e.length ≤ rest.length * bound ∧
      l.done (aggregate keys count p n rest) (visit keys count rest a) x ∧
      r.done (aggregate keys count p n rest) (visit keys count rest b) y := by
  induction rest generalizing n p a b s t with
  | nil => exact ⟨[],s,t,l.nil left,r.nil right,by simp,left,right⟩
  | cons i tail ih =>
    obtain ⟨e,x,y,lx,ry,ne,u,v⟩ := step n i tail p a b s t hp va vb same left right
    rw [List.length_cons,Nat.succ_mul,visit,visit]
    unfold after at u v
    by_cases lt : i < count
    · simp only [if_pos lt] at u v ⊢
      cases ok : G1.keyValidatePoint (keys i) with
      | error err =>
        rw [ok] at u v
        have bad : (G1.keyValidatePoint (keys i)).toOption = none := by rw [ok]; rfl
        rw [rejected bad]
        exact ⟨e,x,y,lx,ry,by omega,u,v⟩
      | ok q =>
        rw [ok] at u v
        rw [accepted lt ok]
        have curve := BlsG1Add.add_on_curve p q hp (BlsAggregateKeys.valid_point _ _ ok).1
        obtain ⟨f,z,w,xz,yw,nf,hz,hw⟩ := ih (n+1) (p.add q) curve
          (updated_valid va _ _) (updated_valid vb _ _) same.next u v
        exact ⟨e ++ f,z,w,l.append lx xz,r.append ry yw,by rw [List.length_append];omega,hz,hw⟩
    · simp only [if_neg lt,outside lt] at u v ⊢
      exact ⟨e,x,y,lx,ry,by omega,u,v⟩

end Walk

#print axioms SameHits.of_public
#print axioms SameHits.next
#print axioms entry_ok
#print axioms entry_bad
#print axioms cached_add
#print axioms Walk.paired_loop

end Crypto.BlsFastAggregateVerifyCached
