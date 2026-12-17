import Proofs.KzgG1Lincomb.Total

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
namespace Crypto.Kzg.G1Lincomb
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Cryptography.Kzg (g1LincombPoints)

variable {n w : Nat}

/-- Control points at the loop headers. Window and bucket numbers count down. -/
inductive Phase where
  | start
  | convert (j : Nat)
  | scan (k j : Nat)
  | clear (k d : Nat)
  | bucket (k j : Nat)
  | running (k d : Nat)
  | accumulate (k d : Nat)
  | combine (k : Nat)
  | twice (k remaining : Nat)
  | done

def afterScan (k : Nat) := if k = 0 then Phase.done else .scan (k-1) 0
def afterBucket (n k j : Nat) := if j+1 < n then Phase.bucket k (j+1) else .running k 255
def afterPartial (k d : Nat) := if d = 1 then Phase.combine k else .running k (d-1)
def afterCombine (k : Nat) := if k = 0 then Phase.done else .twice (k-1) 8

/-- Index 0 is the output. Indices 1 through 257 are the non-temporary
    scratch points. The conversion prefix is tracked by the phase invariant. -/
structure Loop (n : Nat) (S E : Type) where
  p : Bool → Vector Point n
  x : Vector Fr n
  holds : S → Phase → Prop
  has : S → Nat → Bool → Point → Prop
  path : S → List E → S → Prop
  cost : Nat
  append : ∀ {s t u a b}, path s a t → path t b u → path s (a ++ b) u

namespace Loop
variable {S E : Type} (A : Loop n S E)

def Route (s t : S) (m : Nat) := ∃ es, A.path s es t ∧ es.length ≤ m * A.cost

def Write (s t : S) (d : Nat) (v : Bool → Point) :=
  (∀ b, A.has t d b (v b)) ∧ ∀ i, i < 258 → i ≠ d → ∀ b a, A.has s i b a → A.has t i b a

def Move (s : S) (q : Phase) (d : Nat) (v : Bool → Point) :=
  ∃ t, A.Route s t 1 ∧ A.holds t q ∧ A.Write s t d v

def Stay (s : S) (q : Phase) :=
  ∃ t, A.Route s t 1 ∧ A.holds t q ∧ ∀ i, i < 258 → ∀ b a, A.has s i b a → A.has t i b a

structure Prepare : Prop where
  init : ∀ {s}, A.holds s .start →
    A.Move s (if n = 0 then .done else .convert 0) 0 (fun _ => G1.zero)
  convert : ∀ {s j}, j < n → A.holds s (.convert j) →
    A.Stay s (if j+1 < n then .convert (j+1) else .scan 31 0)
  scan : ∀ {s k} (j : Fin n), k < 32 → A.holds s (.scan k j.val) →
    A.Stay s (if (byte A.x k j).val ≠ 0 then .clear k 1
      else if j.val+1 < n then .scan k (j.val+1) else afterScan k)

structure Steps : Prop where
  clear : ∀ {s k d}, k < 32 → 1 ≤ d → d < 258 → A.holds s (.clear k d) →
    A.Move s (if d+1 < 258 then .clear k (d+1) else .bucket k 0) d (fun _ => G1.zero)
  skip : ∀ {s k} (j : Fin n), k < 32 → (byte A.x k j).val = 0 → A.holds s (.bucket k j.val) →
    A.Stay s (afterBucket n k j.val)
  put : ∀ {s k} (j : Fin n), k < 32 → (byte A.x k j).val ≠ 0 → A.holds s (.bucket k j.val) →
    ∀ v : Bool → Point, (∀ b, A.has s (byte A.x k j).val b (v b)) →
    A.Move s (afterBucket n k j.val) (byte A.x k j).val (fun b => G1.add (v b) (A.p b)[j.val])
  running : ∀ {s k d}, k < 32 → 1 ≤ d → d < 256 → A.holds s (.running k d) →
    ∀ a b : Bool → Point, (∀ z, A.has s 256 z (a z)) → (∀ z, A.has s d z (b z)) →
    A.Move s (.accumulate k d) 256 (fun z => G1.add (a z) (b z))
  accumulate : ∀ {s k d}, k < 32 → 1 ≤ d → d < 256 → A.holds s (.accumulate k d) →
    ∀ a b : Bool → Point, (∀ z, A.has s 257 z (a z)) → (∀ z, A.has s 256 z (b z)) →
    A.Move s (afterPartial k d) 257 (fun z => G1.add (a z) (b z))
  combine : ∀ {s k}, k < 32 → A.holds s (.combine k) →
    ∀ a b : Bool → Point, (∀ z, A.has s 0 z (a z)) → (∀ z, A.has s 257 z (b z)) →
    A.Move s (afterCombine k) 0 (fun z => G1.add (a z) (b z))
  twice : ∀ {s k j}, k+1 < 32 → 1 ≤ j → j ≤ 8 → A.holds s (.twice k j) →
    ∀ v : Bool → Point, (∀ z, A.has s 0 z (v z)) →
    A.Move s (if j = 1 then .clear k 1 else .twice k (j-1)) 0 (fun z => G1.add (v z) (v z))

variable {A} {s t u : S} {i j : Nat}
theorem Route.join (h : A.Route s t i) (g : A.Route t u j) : A.Route s u (i+j) := by
  obtain ⟨a,p,la⟩ := h
  obtain ⟨b,q,lb⟩ := g
  exact ⟨_,A.append p q,by rw [List.length_append,Nat.add_mul];omega⟩

theorem Route.weaken (h : A.Route s t i) (le : i ≤ j) : A.Route s t j := by
  obtain ⟨a,p,la⟩ := h
  exact ⟨a,p,la.trans (Nat.mul_le_mul_right _ le)⟩

end Loop
end Crypto.Kzg.G1Lincomb
