import Proofs.KzgProofImpl.X86ArgTrace
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Edge} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)

def Edge.start : Edge → Nat
  | .evaluate => 48
  | .domain => 60
  | .hit => 242
  | .linear => 351

def Edge.prepare : Edge → Cpu → Cpu
  | .evaluate => execute header
  | .domain => execute domainArgs
  | .hit => execute hitArgs
  | .linear => execute linearArgs

def Edge.trace : Edge → Cpu → List (Event)
  | .evaluate => parentTrace header
  | .domain => parentTrace domainArgs
  | .hit => parentTrace hitArgs
  | .linear => parentTrace linearArgs

def Edge.memory (r : Request) : Edge → Arm64.Memory → Arm64.Memory
  | .evaluate => reserve r
  | .domain => id
  | .hit => reserve r
  | .linear => mark r


def Edge.Input (c : Context) (s : Cpu) (k : Edge) : Prop :=
  k = .evaluate → Initialized c.entry s

def Edge.Target (c : Context) (k : Edge) : Prop := canonical (Edge.receiver c.adx c.base k) = true

variable {es : List (Event)}

structure Transit (c : Context) (k : Edge) (s u : Cpu) (es : List (Event)) : Prop where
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
    (p : s.rip = c.base + BitVec.ofNat 64 (Edge.start k)) :
    Staged c k s (k.prepare s) (Edge.memory c.req k (view s)) ∧
    c.Path s (k.trace s) (k.prepare s) := by
  cases k with
  | evaluate => exact ⟨h.header_stage (a rfl) p,h.header_path (a rfl) p⟩
  | domain => exact ⟨h.domainArgs_stage p,h.domainArgs_path p⟩
  | hit => exact ⟨h.hitArgs_stage p,h.hitArgs_path p⟩
  | linear => exact ⟨h.linearArgs_stage p,h.linearArgs_path p⟩

theorem transit_pair (h : Running c s) (g : Running d t) (same : Public c d)
    (a : Edge.Input c s k) (b : Edge.Input d t k) (l : Edge.Target c k) (r : Edge.Target d k)
    (p : s.rip = c.base + BitVec.ofNat 64 (Edge.start k)) (q : t.rip = d.base + BitVec.ofNat 64 (Edge.start k)) :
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
    ⟨h.active.step m x.same,x.regs,x.live,h.mulCode,h.target,h.resume⟩
  have right : Running d (k.prepare t) :=
    ⟨g.active.step n y.same,y.regs,y.live,g.mulCode,g.target,g.resume⟩
  have first := left.push x.pc l
  have second := right.push y.pc r
  have edge : Edge.events c.adx k (k.prepare s) = Edge.events d.adx k (k.prepare t) := by
    rw [same.adx]
    apply Edge.events_eq
    · rw [x.pc,y.pc,same.base]
    · exact x.regs.stack.trans ((congrArg Stack.low same.stack).trans y.regs.stack.symm)
  refine ⟨_,_,_,⟨h,a,m.append first.path,x,first⟩,⟨g,b,?_,y,second⟩,?_⟩
  · rw [pub.1,edge]
    exact n.append second.path
  · rw [List.length_append]
    exact Nat.add_le_add pub.2 (show (Edge.events c.adx k (k.prepare s)).length ≤ 1 by exact Nat.le_refl 1)

end Crypto.Kzg.ProofImpl.X86_64
