import Proofs.KzgVerifyCellKzgProofBatch.X86PacketAddRun
import Proofs.KzgVerifyCellKzgProofBatch.PacketStable

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open X86 Crypto.X86_64

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {a : Values}

variable {z : Cpu} {p : Address} {last : Bool} {xs : Events}
attribute [local irreducible] entered

def addCost (c : Context) :=
  if c.adx then Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.cost else
    Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.cost

inductive Addition (c : Context) (last : Bool) (l : Layout) (v : Input) (p : Address)
    (s : Cpu) : Events → Cpu → Prop where
  | normal {xs u} (h : AddCall c last l v p s) (r : Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.Run h.child xs u) :
      Addition c last l v p s xs u
  | fast {xs u} (h : FastAdd c last l v p s) (r : Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.Run h.child xs u) :
      Addition c last l v p s xs u

theorem Addition.facts (h : Addition c last l v p s xs u) :
    Here c (addition last) l v p s ∧ xs.length = addCost c ∧
    AddResult c last l v p (entered c (addition last) s) u := by
  cases h with
  | normal d r =>
    refine ⟨d.here,by rw [addCost,d.profile];exact r.length,?_⟩
    rw [← d.cpu]
    exact d.result r
  | fast d r =>
    refine ⟨d.here,by rw [addCost,d.profile];exact r.length,?_⟩
    rw [← d.cpu]
    exact d.result r

def Permit (c : Context) (last : Bool) (l : Layout) (v : Input) (p : Address) (s : Cpu) :=
  Nonempty (AddCall c last l v p s) ∨ Nonempty (FastAdd c last l v p s)

theorem Permit.pair (h : Permit c last l v p s) (g : Permit c last l v p t) :
    ∃ log u w, Addition c last l v p s log u ∧ Addition c last l v p t log w := by
  unfold Permit at h g
  rcases h with d|d <;> rcases g with e|e <;> obtain ⟨d⟩ := d <;> obtain ⟨e⟩ := e
  · obtain ⟨_,_,_,m,n,_⟩ := d.paired e
    exact ⟨_,_,_,.normal d m,.normal e n⟩
  · have f := d.profile.symm.trans e.profile
    cases f
  · have f := d.profile.symm.trans e.profile
    cases f
  · obtain ⟨_,_,_,m,n,_⟩ := d.paired e
    exact ⟨_,_,_,.fast d m,.fast e n⟩

variable (room : Table.Room l v (stack z))
include room

theorem Addition.kept (h : Addition c last l v (stack z).body s xs u)
    (q : Address) (free : ¬(stack z).full.Contains q)
    (away : ¬(outputSlot (l.scratch v) last).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  obtain ⟨d,_,e⟩ := h.facts
  exact (e.frame q (fun hit => free (d.addState.frame room q hit)) away).trans
    (d.stackOnly room q free)

theorem Addition.subtract (h : Addition c false l v (stack z).body s xs u)
    (before : Assembly.Flipped v (l.scratch v) (byteView s.mem) a) :
    Assembly.Subtracted v (l.scratch v) (byteView u.mem) a := by
  obtain ⟨d,_,e⟩ := h.facts
  have initial := before.move room (d.stackOnly room)
  exact initial.subtract (room.space.valid.workspace room.ready.space) e.value
    (fun q hit => e.frame q (fun bad => room.space.scratch q ⟨d.addState.frame room q bad,hit⟩))

theorem Addition.add (h : Addition c true l v (stack z).body s xs u)
    (before : Assembly.Subtracted v (l.scratch v) (byteView s.mem) a) :
    Assembly.Added v (l.scratch v) (byteView u.mem) a := by
  obtain ⟨d,_,e⟩ := h.facts
  have initial := before.move room (d.stackOnly room)
  exact initial.add (room.space.valid.workspace room.ready.space) e.value
    (fun q hit => e.frame q (fun bad => room.space.scratch q ⟨d.addState.frame room q bad,hit⟩))

#print axioms Addition.facts
#print axioms Permit.pair
#print axioms Addition.kept
#print axioms Addition.subtract
#print axioms Addition.add
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
