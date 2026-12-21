import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketAddRun
import Proofs.KzgVerifyCellKzgProofBatch.PacketStable

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.Kzg.VerifyImpl.RISCV64 (cycleEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {a : Values}

variable {z : CPU} {p : Address} {last : Bool} {xs : Events}
attribute [local irreducible] entered

def addCost (_c : Context) :=
  Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.cost

inductive Addition (c : Context) (last : Bool) (l : Layout) (v : Input) (p : Address)
    (s : CPU) : Events → CPU → Prop where
  | normal {xs u} (h : AddCall c last l v p s) (r : Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.Run h.child xs u) :
      Addition c last l v p s xs u

theorem Addition.facts (h : Addition c last l v p s xs u) :
    Here c (addition last) l v p s ∧ xs.length = addCost c ∧
    AddResult c last l v p (entered c (addition last) s) u := by
  cases h with
  | normal d r =>
    refine ⟨d.here,r.length,?_⟩
    rw [← d.cpu]
    exact d.result r

def Permit (c : Context) (last : Bool) (l : Layout) (v : Input) (p : Address) (s : CPU) :=
  Nonempty (AddCall c last l v p s)

theorem Permit.pair (h : Permit c last l v p s) (g : Permit c last l v p t) :
    ∃ log u w, Addition c last l v p s log u ∧ Addition c last l v p t log w := by
  obtain ⟨d⟩ := h
  obtain ⟨e⟩ := g
  obtain ⟨_,_,_,m,n,_⟩ := d.paired e
  exact ⟨_,_,_,.normal d m,.normal e n⟩

variable (room : Table.Room l v (stack z))
include room

theorem Addition.kept (h : Addition c last l v (stack z).body s xs u)
    (q : Address) (free : ¬(stack z).full.Contains q)
    (away : ¬(outputSlot (l.scratch v) last).Contains q) :
    u.mem.cells q = s.mem.cells q := by
  obtain ⟨d,_,e⟩ := h.facts
  exact (e.frame q (fun hit => free (d.addState.frame room q hit)) away).trans
    (d.stackOnly q free)

theorem Addition.subtract (h : Addition c false l v (stack z).body s xs u)
    (before : Assembly.Flipped v (l.scratch v) s.mem a) :
    Assembly.Subtracted v (l.scratch v) u.mem a := by
  obtain ⟨d,_,e⟩ := h.facts
  have initial := before.move room (d.stackOnly)
  exact initial.subtract (room.space.valid.workspace room.ready.space) e.value
    (fun q hit => e.frame q (fun bad => room.space.scratch q ⟨d.addState.frame room q bad,hit⟩))

theorem Addition.add (h : Addition c true l v (stack z).body s xs u)
    (before : Assembly.Subtracted v (l.scratch v) s.mem a) :
    Assembly.Added v (l.scratch v) u.mem a := by
  obtain ⟨d,_,e⟩ := h.facts
  have initial := before.move room (d.stackOnly)
  exact initial.add (room.space.valid.workspace room.ready.space) e.value
    (fun q hit => e.frame q (fun bad => room.space.scratch q ⟨d.addState.frame room q bad,hit⟩))

#print axioms Addition.facts
#print axioms Permit.pair
#print axioms Addition.kept
#print axioms Addition.subtract
#print axioms Addition.add
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
