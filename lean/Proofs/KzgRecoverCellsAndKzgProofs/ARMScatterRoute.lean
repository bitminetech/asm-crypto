import Proofs.KzgRecoverCellsAndKzgProofs.ARMScatterTables

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : State} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

open Transform (Rooted First Second Reversal Natural rootBound reverseBound)

structure Trace where
  init : Log
  zero : Log
  copy : Log
  setup : Log
  reverse : Log
  reduced : Log
  small : Log

def Trace.length (a : Trace) :=
  a.init.length + a.zero.length + a.copy.length + a.setup.length + a.reverse.length +
    a.reduced.length + a.small.length

def budget (v : Input) := 49155 + 2073 * v.indices.length + 26 + reverseBound + rootBound 128

abbrev Cleared (c : Context) (l : Layout) (v : Input) :=
  Clear.Run .extended c (area l v .extended).base

structure Route (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (s : State) (log : Trace) (z : State) where
  start : Rooted c l v u ys s
  empty : State
  clear : Cleared c l v s log.init log.zero empty
  next : State
  copy : History c empty log.copy next
  placed : End c l v u ys next
  reversal : Second c next
  middle : State
  perm : Reversal reversal log.setup log.reverse middle
  small : First .small c middle
  roots : Natural small log.reduced log.small z

structure Access (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (s : State) : Prop where
  clear : Clear.Rights .extended c (area l v .extended).base s
  mapped : ∀ {a b t}, Cleared c l v s a b t → Mapped u.mem t.mem
  move : Permit c l v u ys
  reverse : ∀ {a b t f m}, Cleared c l v s a b t → History c t f m → End c l v u ys m →
    Nonempty (Second c m)
  reduced : ∀ {a b t f m d e z} {k : Second c m}, Cleared c l v s a b t →
    History c t f m → End c l v u ys m → Reversal k d e z → Nonempty (First .small c z)

variable {log : Trace}

theorem Route.tables (h : Route c l v u ys s log z) : Tables c l v u ys z :=
  (h.placed.extension h.perm).tables h.roots

attribute [local irreducible] rootBound reverseBound

theorem Access.paired (p : Access c l v u ys s) (q : Access c l v w ys t)
    (h : Rooted c l v u ys s) (g : Rooted c l v w ys t) (sp : u.sp = w.sp) :
    ∃ log : Trace, ∃ m k, log.length ≤ budget v ∧
      Nonempty (Route c l v u ys s log m) ∧ Nonempty (Route c l v w ys t log k) := by
  obtain ⟨a,b,z,y,r,d,zero,zero'⟩ := p.clear.paired q.clear h g sp
  obtain ⟨f,m,k,first,second,x₁,x₂,len⟩ :=
    p.move.paired q.move sp (p.mapped r) (q.mapped d) zero zero'
  obtain ⟨c₁⟩ := p.reverse r first x₁
  obtain ⟨c₂⟩ := q.reverse d second x₂
  obtain ⟨e,j,i,n,ra,rb,aa,bb⟩ := x₁.paired x₂ c₁ c₂ sp
  obtain ⟨j₁⟩ := p.reduced r first x₁ ra
  obtain ⟨j₂⟩ := q.reduced d second x₂ rb
  obtain ⟨o,l',k₁,k₂,ar,br,_,_⟩ := aa.paired bb j₁ j₂ sp
  refine ⟨⟨a,b,f,e,j,o,l'⟩,k₁,k₂,?_,⟨⟨h,z,r,m,first,x₁,c₁,i,ra,j₁,ar⟩⟩,
    ⟨⟨g,y,d,k,second,x₂,c₂,n,rb,j₂,br⟩⟩⟩
  have clearing := r.cost
  have reverse := ra.bound
  have reduced : l'.length ≤ rootBound 128 := ar.bound
  have setup := ra.count
  have initial := ar.count
  simp only [Trace.length,budget]
  omega

#print axioms Route.tables
#print axioms Access.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
