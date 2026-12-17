import Proofs.KzgG1Fft.Butterfly

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.G1Fft
open Crypto.Kzg.BatchInverse (Stack Outside residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

inductive Boundary where
  | phase (p : Phase)
  | args (op : Site) (c : Cursor)
  | copy (c : Cursor)
  | latch (c : Cursor)

def afterCall (c : Cursor) : Site → Boundary
  | .canonical => .args .mul c
  | .mul => .args .neg c
  | .neg => .args .diff c
  | .diff => .args .sum c
  | .sum => .copy c

structure Engine (r : Request) (f : Stack) (S E : Type) where
  layout : Layout r f
  src : Bool → Nat → Point
  roots : Bool → Nat → Fr
  memory : S → Bool → Arm64.Memory
  holds : S → Boundary → Prop
  path : S → List E → S → Prop
  cost : Nat
  append : ∀ {s t u a b}, path s a t → path t b u → path s (a ++ b) u

namespace Engine
variable {r : Request} {f : Stack} {S E : Type} (A : Engine r f S E)

def asLoop : Loop r.k S E where
  src := A.src
  roots := A.roots
  data := fun s b => cells r.state (A.memory s b)
  canonical := fun s b => Canonical r.state (A.memory s b) r.n
  atPhase := fun s p => A.holds s (.phase p)
  path := A.path
  cost := 8 * A.cost
  append := A.append

def Step (s t : S) := ∃ e, A.path s e t ∧ e.length ≤ A.cost
def Local (s t : S) := ∀ b, Outside f.area (A.memory s b) (A.memory t b)

structure Ordinary : Prop where
  start : ∀ {s d m}, A.holds s (.phase (.guard d m)) → 0 < m → m < 2^64 →
    ∃ t, A.Step s t ∧ A.holds t (.phase (.butterfly d m 0)) ∧ A.Local s t
  advance : ∀ {s d m}, A.holds s (.phase (.nextStage d m)) → m < 2^64 →
    ∃ t, A.Step s t ∧ A.holds t (.phase (.guard (d+1) (m/2))) ∧ A.Local s t
  finish : ∀ {s}, A.holds s (.phase (.guard r.k 0)) →
    ∃ t, A.Step s t ∧ A.holds t (.phase .done) ∧ A.Local s t
  next : ∀ {s c}, A.holds s (.latch c) → c.Valid r.k →
    ∃ t, A.Step s t ∧ A.holds t (.phase (nextPair r.k c.d c.m c.j)) ∧ A.Local s t

structure Operations : Prop where
  locate : ∀ {s} (c : Cursor), c.Valid r.k →
    A.holds s (.phase (.butterfly c.d c.m c.j)) →
    ∃ t, A.Step s t ∧ A.holds t (.args .canonical c) ∧ A.Local s t ∧
      ∀ b, residue (A.memory t b) (factor r c).base = encodeValue (A.roots b c.root)
  call : ∀ {s c} (op : Site) (v : Bool → Sample), A.holds s (.args op c) →
    c.Valid r.k → (∀ b, Inputs r f c (A.memory s b) (v b) op) →
    ∃ t, A.Step s t ∧ A.holds t (afterCall c op) ∧
      ∀ b, Applied r f c op (A.memory s b) (A.memory t b) (v b)
  copy : ∀ {s c}, A.holds s (.copy c) → c.Valid r.k →
    ∃ t, A.Step s t ∧ A.holds t (.latch c) ∧
      ∀ b, Copied (buffer f) (loSlot r c) (A.memory s b) (A.memory t b)

variable {A} {s t u : S} {a : Nat}

def Route (A : Engine r f S E) (s t : S) (n : Nat) :=
  ∃ e, A.path s e t ∧ e.length ≤ n*A.cost

theorem Step.route (h : A.Step s t) : A.Route s t 1 := by
  simpa only [Route,Nat.one_mul] using h

theorem Route.more (h : A.Route s t a) (g : A.Step t u) : A.Route s u (a+1) := by
  obtain ⟨e,p,le⟩ := h
  obtain ⟨q,v,lq⟩ := g
  exact ⟨e++q,A.append p v,by rw [List.length_append,Nat.succ_mul]; exact Nat.add_le_add le lq⟩

theorem Route.run (h : A.Route s t a) (bound : a ≤ 8) : A.asLoop.Run s t 1 := by
  obtain ⟨e,p,le⟩ := h
  exact ⟨e,p,by rw [Nat.one_mul];exact le.trans (Nat.mul_le_mul_right _ bound)⟩

theorem Local.eqData (h : A.Local s t) : A.asLoop.EqData s t :=
  fun b => ⟨canonical_move A.layout (h b), fun _ hi =>
    congrArg Crypto.BlsG1Double.decode (state_same A.layout (h b) hi)⟩

theorem steps (control : A.Ordinary) (ops : A.Operations) : A.asLoop.Steps := by
  constructor
  · intro s d m guard positive fit
    obtain ⟨t,path,first,keep⟩ := control.start guard positive fit
    exact ⟨t,path.route.run (by decide),first,keep.eqData⟩
  · intro s d m j total hj entry stage
    let c : Cursor := ⟨d,2^m,j⟩
    have hc : c.Valid r.k := Cursor.valid total hj
    let v := fun b => sample r c (A.memory s b) (A.roots b c.root)
    obtain ⟨a,pa,first,preserve,root⟩ := ops.locate c hc entry
    have points (b : Bool) := begin_pair A.layout hc (stage b).1
      (fun i hi => ((stage b).2 i hi).actual) (preserve b) (A.roots b c.root)
    obtain ⟨b,pb,mul,h₀⟩ := ops.call .canonical v first hc root
    obtain ⟨e,pe,neg,h₁⟩ := ops.call .mul v mul hc
      (fun i => high_ready A.layout hc (points i).2 (h₀ i))
    obtain ⟨g,pg,diff,h₂⟩ := ops.call .neg v neg hc (fun i => (h₁ i).result)
    have lo (i : Bool) := low_ready A.layout hc (points i).1 (h₀ i) (h₁ i) (h₂ i)
    obtain ⟨w,pw,sum,h₃⟩ := ops.call .diff v diff hc lo
    obtain ⟨z,pz,write,h₄⟩ := ops.call .sum v sum hc
      (fun i => sum_ready A.layout hc (h₁ i) (h₂ i) (lo i) (h₃ i))
    obtain ⟨y,py,latch,copy⟩ := ops.copy write hc
    obtain ⟨x,px,next,last⟩ := control.next latch hc
    have path := (((((((pa.route.more pb).more pe).more pg).more pw).more pz).more py).more px)
    exact ⟨x,path.run (by decide),next,fun i => pair_result A.layout hc (stage i).1 (preserve i)
      (h₀ i) (h₁ i) (h₂ i) (h₃ i) (h₄ i) (copy i) (last i) (a := A.roots i c.root) rfl⟩
  · intro s d m endStage fit
    obtain ⟨t,path,after,keep⟩ := control.advance endStage fit
    exact ⟨t,path.route.run (by decide),after,keep.eqData⟩
  · intro s guard
    obtain ⟨t,path,after,keep⟩ := control.finish guard
    exact ⟨t,path.route.run (by decide),after,keep.eqData⟩

#print axioms steps
end Engine
end Crypto.Kzg.G1Fft
