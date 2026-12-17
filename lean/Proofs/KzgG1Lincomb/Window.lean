import Reference.KzgG1Lincomb

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 240000
namespace Crypto.Kzg.G1Lincomb
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Cryptography.Kzg (g1LincombPoints)

variable {n w : Nat}

def values (x : Vector Fr n) := x.map (fun a => a.val)
def windows (x : Vector Fr n) := (G1.msmMaxBits (values x) + 7) / 8

def sum (p : Vector Point n) (x : Vector Fr n) (k : Fin w) :=
  (G1.msmRunning (G1.msmBuckets p ((values x).map (G1.msmDigits w)) k.rev)).1

def foldWindows (p : Vector Point n) (x : Vector Fr n) (w : Nat) :=
  (List.finRange w).foldl (fun acc k => G1.msmCombine w acc k.val (sum p x k)) G1.zero

private theorem spawned {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

private theorem ranked {α β : Type} (f : α → β) (g : β → α → β → β) (l : List α) (a : β) :
    (l.zip (l.map fun k => Task.spawn fun _ => f k)).foldl
      (fun acc pair => g acc pair.1 pair.2.get) a =
    l.foldl (fun acc k => g acc k (f k)) a := by
  induction l generalizing a with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.foldl_cons,spawned]
    exact ih _

private def takeV {α : Type} (a : Array α) (m : Nat) (h : m ≤ a.size) : Vector α m :=
  Vector.ofFn fun j => a[j.val]'(Nat.lt_of_lt_of_le j.isLt h)

private def takeX (a : Array Fr) (m : Nat) (h : m ≤ a.size) : Vector Nat m :=
  Vector.ofFn fun j => (a[j.val]'(Nat.lt_of_lt_of_le j.isLt h)).val

private def parallel (pts : Vector Point n) (vals : Vector Nat n) : Point :=
  if n = 0 then G1.zero
  else if G1.msmMaxBits vals = 0 then G1.zero
  else
    let nW := (G1.msmMaxBits vals + 8 - 1) / 8
    let digits := vals.map (G1.msmDigits nW)
    let order := List.finRange nW
    let sums := order.map fun kk => Task.spawn fun _ =>
      (G1.msmRunning (G1.msmBuckets pts digits kk.rev)).1
    (order.zip sums).foldl (fun acc w => G1.msmCombine nW acc w.1.val w.2.get) G1.zero

private theorem parallel_eq (p : Array Point) (x : Array Fr) :
    G1.msm p x = parallel (takeV p (min p.size x.size) (Nat.min_le_left _ _))
      (takeX x _ (Nat.min_le_right _ _)) := by
  unfold G1.msm
  simp only [spawned]
  rfl

private theorem take_eq (p : Vector Point n) (x : Vector Fr n) (m : Nat)
    (hp : m ≤ p.toArray.size) (hx : m ≤ x.toArray.size) (h : m = n) :
    parallel (takeV p.toArray m hp) (takeX x.toArray m hx) = parallel p (values x) := by
  subst m
  congr 1
  · ext i hi
    simp [takeV]
  · ext i hi
    simp [takeX,values]

theorem sequential (p : Vector Point n) (x : Vector Fr n) :
    G1.msm p.toArray x.toArray = foldWindows p x (windows x) := by
  rw [parallel_eq,take_eq p x _ _ _ (by simp)]
  unfold parallel
  by_cases h : n = 0
  · subst n
    simp only [if_true]
    have hw : windows x = 0 := by simp [windows,G1.msmMaxBits]
    rw [hw]
    rfl
  dsimp only
  rw [if_neg h,show G1.msmMaxBits (values x) + 8 - 1 = G1.msmMaxBits (values x) + 7 by omega]
  split
  · rename_i e
    unfold windows
    rw [e]
    rfl
  · exact ranked (fun k : Fin (windows x) => sum p x k) (fun a k y => G1.msmCombine (windows x) a k.val y) (List.finRange (windows x)) G1.zero

theorem sum_correct (p : Vector Point n) (x : Vector Fr n) :
    g1LincombPoints p.toArray x.toArray = .ok (foldWindows p x (windows x)) := by
  rw [← sequential]
  unfold g1LincombPoints
  simp only [Vector.size_toArray,ne_eq,not_true_eq_false, ↓reduceIte]
  split
  · subst n
    simp [G1.msm]
    rfl
  · rfl

#print axioms sum_correct
end Crypto.Kzg.G1Lincomb
