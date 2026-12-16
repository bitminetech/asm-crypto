import Proofs.KzgFft.Iteration
import Proofs.KzgFft.Stages

set_option autoImplicit false
namespace Crypto.Kzg.Fft
open Crypto.Kzg.BatchInverse (Stack Outside Stored slot residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

structure Cursor where
  d : Nat
  m : Nat
  j : Nat

def Cursor.inputs (c : Cursor) (r : Request) : Field → Coords
  | .double => scaleCoords 0
  | .scale => scaleCoords c.j
  | _ => coords r c.m (2^c.d) c.j

inductive Boundary where
  | phase (p : Phase)
  | args (op : Field) (c : Cursor)
  | copy (c : Cursor)
  | latch (c : Cursor)
  | initialize
  | scaleCopy (j : Nat)
  | scaleLatch (j : Nat)

def beforeCall (op : Field) (c : Cursor) : Boundary :=
  match op with
  | .scale => .phase (.normalize c.j)
  | _ => .args op c

def afterCall (op : Field) (c : Cursor) : Boundary :=
  match op with
  | .mul => .args .sub c
  | .sub => .args .add c
  | .add => .copy c
  | .double => .initialize
  | .scale => .scaleCopy c.j

/-- The state contains both runs. Paths use one common list of native events. -/
structure Engine (r : Request) (f : Stack) (S E : Type) where
  layout : Layout r f
  roots : Samples r.k
  memory : S → Bool → Arm64.Memory
  holds : S → Boundary → Prop
  path : S → List E → S → Prop
  cost : Nat
  append : ∀ {s t u a b}, path s a t → path t b u → path s (a ++ b) u

namespace Engine
variable {r : Request} {f : Stack} {S E : Type} (A : Engine r f S E)

def asLoop : Loop r.k S E where
  inverse := r.inverse
  roots := A.roots
  data := fun s b => cells r.state (A.memory s b)
  atPhase := fun s p => A.holds s (.phase p)
  path := A.path
  cost := 6 * A.cost
  append := A.append

def Step (s t : S) := ∃ e, A.path s e t ∧ e.length ≤ A.cost
def Local (s t : S) := ∀ b, Outside f.area (A.memory s b) (A.memory t b)
def Same (s t : S) := ∀ b, A.memory s b = A.memory t b
def Stable (s : S) := ∀ b, Represents (cells r.roots (A.memory s b)) (A.roots b)
def Factor (s : S) := ∀ b, residue (A.memory s b) (acc f).base = encodeValue (scale r.k)

structure Ordinary : Prop where
  start : ∀ {s d m}, A.holds s (.phase (.guard d m)) → 0 < m →
    ∃ t, A.Step s t ∧ A.holds t (.phase (.butterfly d m 0)) ∧ A.Local s t
  advance : ∀ {s d m}, A.holds s (.phase (.nextStage d m)) →
    ∃ t, A.Step s t ∧ A.holds t (.phase (.guard (d+1) (m/2))) ∧ A.Local s t
  finish : ∀ {s}, A.holds s (.phase (.guard r.k 0)) →
    ∃ t, A.Step s t ∧ A.holds t (.phase .mode) ∧ A.Local s t
  forward : ∀ {s}, A.holds s (.phase .mode) → r.inverse = false →
    ∃ t, A.Step s t ∧ A.holds t (.phase .done) ∧ A.Local s t
  next : ∀ {s c}, A.holds s (.latch c) → c.j < r.n / 2 →
    ∃ t, A.Step s t ∧ A.holds t (.phase (nextPair r.k c.d c.m c.j)) ∧ A.Local s t
  init : ∀ {s}, A.holds s .initialize → A.Factor s →
    ∃ t, A.Step s t ∧ A.holds t (.phase (.normalize 0)) ∧ A.Local s t
  scaleNext : ∀ {s j}, A.holds s (.scaleLatch j) → j < r.n → A.Factor s →
    ∃ t, A.Step s t ∧ A.holds t (.phase (nextScale r.k j)) ∧ A.Same s t

structure Operations : Prop where
  call : ∀ {s c op} {x y : Bool → Fr}, A.holds s (beforeCall op c) →
    op.Legal (c.inputs r op) r.n →
    (∀ b, Inputs r f (c.inputs r op) op (A.memory s b) (x b) (y b)) →
    ∃ t, A.Step s t ∧ A.holds t (afterCall op c) ∧
      ∀ b, Applied r f (c.inputs r op) op (A.memory s b) (A.memory t b) (x b) (y b)
  locate : ∀ {s d m j}, 2^r.k = m*(2*2^d) → j < m*2^d →
    A.holds s (.phase (.butterfly d m j)) →
    ∃ t, A.Step s t ∧ A.holds t (.args .mul ⟨d,m,j⟩) ∧ A.Local s t ∧ A.Stable t
  copy : ∀ {s c}, A.holds s (.copy c) → (c.inputs r .add).lo < r.n →
    ∃ t, A.Step s t ∧ A.holds t (.latch c) ∧
      ∀ b, Stored (slot r.state (c.inputs r .add).lo) (A.memory s b) (A.memory t b)
        (residue (A.memory s b) (acc f).base)
  write : ∀ {s}, A.holds s (.phase .mode) → r.inverse = true →
    ∃ t, A.Step s t ∧ A.holds t (.args .double ⟨0,0,0⟩) ∧ A.Local s t ∧
      ∀ b, residue (A.memory t b) (temp f).base = encodeValue (half r.k)
  factor : ∀ {s j}, A.holds s (.phase (.normalize j)) → A.Factor s
  scaleCopy : ∀ {s j}, A.holds s (.scaleCopy j) → j < r.n →
    ∃ t, A.Step s t ∧ A.holds t (.scaleLatch j) ∧
      ∀ b, Stored (slot r.state j) (A.memory s b) (A.memory t b)
        (residue (A.memory s b) (temp f).base)

variable {A} {s t u : S} {a b : Nat}

def Route (A : Engine r f S E) (s t : S) (n : Nat) :=
  ∃ e, A.path s e t ∧ e.length ≤ n*A.cost

theorem Step.route (h : A.Step s t) : A.Route s t 1 := by
  simpa only [Route,Nat.one_mul] using h

theorem Route.more (h : A.Route s t a) (g : A.Step t u) : A.Route s u (a+1) := by
  obtain ⟨e,p,le⟩ := h
  obtain ⟨q,v,lq⟩ := g
  exact ⟨e++q,A.append p v,by rw [List.length_append,Nat.succ_mul]; exact Nat.add_le_add le lq⟩

theorem Route.run (h : A.Route s t a) (bound : a ≤ 6) : A.asLoop.Run s t 1 := by
  obtain ⟨e,p,le⟩ := h
  exact ⟨e,p,by rw [Nat.one_mul];exact le.trans (Nat.mul_le_mul_right _ bound)⟩

theorem Local.eqData (h : A.Local s t) : A.asLoop.EqData s t :=
  fun b _ hi => state_same A.layout (h b) hi

end Engine
end Crypto.Kzg.Fft
