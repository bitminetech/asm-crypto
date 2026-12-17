import Proofs.KzgProofImpl.ARMArgTrace
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Edge} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

def Edge.start : Edge → Nat
  | .evaluate => 68
  | .domain => 80
  | .hit => 220
  | .linear => 292

def Edge.prepare : Edge → State → State
  | .evaluate => runDecoded header
  | .domain => runDecoded domainArgs
  | .hit => runDecoded hitArgs
  | .linear => runDecoded linearArgs

def Edge.trace : Edge → State → List (InstructionObservation)
  | .evaluate => decodedEvents header
  | .domain => decodedEvents domainArgs
  | .hit => decodedEvents hitArgs
  | .linear => decodedEvents linearArgs

def Edge.memory (r : Request) : Edge → Arm64.Memory → Arm64.Memory
  | .evaluate => reserve r
  | .domain => id
  | .hit => reserve r
  | .linear => mark r


def Edge.Input (c : Context) (s : State) (k : Edge) : Prop :=
  k = .evaluate → Initialized c.entry s

def Edge.Target (c : Context) (k : Edge) : Prop := True

variable {es : List (InstructionObservation)}

structure Transit (c : Context) (k : Edge) (s u : State) (es : List (InstructionObservation)) : Prop where
  start : Running c s
  initial : Edge.Input c s k
  path : c.Path s es u
  stage : Staged c k s (k.prepare s) (Edge.memory c.req k (view s))
  push : Pushed c k (k.prepare s) u

theorem Transit.memory (a : Transit c k s u es) :
    Outside c.frame.callee (Edge.memory c.req k (view s)) (view u) := by
  rw [← a.stage.mem]
  exact a.push.store

theorem Transit.keep (a : Transit c k s u es) : Preserved c.req c.frame (view s) (view u) := by
  have l := a.start.active.ready.layout
  have b := Preserved.stack a.push.store l.child l.callee_saved (r := c.req)
  exact ⟨fun p h g => (b.frame p h g).trans (a.stage.same.frame p h g),
    fun p h => (b.saved p h).trans (a.stage.same.saved p h)⟩

theorem Running.stage (h : Running c s) (a : Edge.Input c s k)
    (p : s.pc = c.base + BitVec.ofNat 64 (Edge.start k)) :
    Staged c k s (k.prepare s) (Edge.memory c.req k (view s)) ∧
    c.Path s (k.trace s) (k.prepare s) := by
  cases k with
  | evaluate => exact ⟨h.header_stage (a rfl) p,h.header_path (a rfl) p⟩
  | domain => exact ⟨h.domainArgs_stage p,h.domainArgs_path p⟩
  | hit => exact ⟨h.hitArgs_stage p,h.hitArgs_path p⟩
  | linear => exact ⟨h.linearArgs_stage p,h.linearArgs_path p⟩

theorem transit_pair (h : Running c s) (g : Running d t) (same : Public c d)
    (a : Edge.Input c s k) (b : Edge.Input d t k) (l : Edge.Target c k) (r : Edge.Target d k)
    (p : s.pc = c.base + BitVec.ofNat 64 (Edge.start k)) (q : t.pc = d.base + BitVec.ofNat 64 (Edge.start k)) :
    ∃ u v es, Transit c k s u es ∧ Transit d k t v es ∧ es.length ≤ 21 := by
  have pub : k.trace s = k.trace t ∧ (k.trace s).length ≤ 20 := by
    cases k with
    | evaluate => exact header_public h g same (a rfl) (b rfl) p q
    | domain => exact domainArgs_public h g same p q
    | hit => exact hitArgs_public h g same p q
    | linear => exact linearArgs_public h g same p q
  obtain ⟨x,m⟩ := h.stage a p
  obtain ⟨y,n⟩ := g.stage b q
  have left : Running c (k.prepare s) :=
    ⟨h.active.step m x.same,x.regs,x.live,h.mulCode⟩
  have right : Running d (k.prepare t) :=
    ⟨g.active.step n y.same,y.regs,y.live,g.mulCode⟩
  have first := left.push x.pc
  have second := right.push y.pc
  have edge : Edge.events k (k.prepare s) = Edge.events k (k.prepare t) := by
    apply Edge.events_eq
    · rw [x.pc,y.pc,same.base]
    · exact x.regs.stack.trans ((congrArg Stack.low same.stack).trans y.regs.stack.symm)
  refine ⟨_,_,_,⟨h,a,m.append first.path,x,first⟩,⟨g,b,?_,y,second⟩,?_⟩
  · rw [pub.1,edge]
    exact n.append second.path
  · rw [List.length_append]
    exact Nat.add_le_add pub.2 (show (Edge.events k (k.prepare s)).length ≤ 1 by exact Nat.le_refl 1)

end Crypto.Kzg.ProofImpl.ARM64
