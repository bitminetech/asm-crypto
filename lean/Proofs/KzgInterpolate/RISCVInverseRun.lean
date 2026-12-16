import Proofs.KzgInterpolate.RISCVInverseSerial

set_option autoImplicit false
set_option maxHeartbeats 185000
set_option maxRecDepth 2400
namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encode_decodeValue)
open Crypto.Kzg.FrPow.RISCV64 (totalStack)

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees)
open Crypto.Kzg.FrInverse.Qualified.RISCV64 (entered)
open Crypto.Kzg.FrPow.RISCV64.Inverse.Interpolation (nested Nested Ambient)

structure FullEnvironment (base : Addr) (s : CPU) extends Environment base s where
  privacy : ∀ tick cpu p, (inverseSlot s).Contains p → ¬(event tick cpu).reads p

theorem full_held {base : Addr} {s : CPU} {p : Addr} (h : (fullScope base s).protected p) :
    (scope base s).protected p := h.elim (fun x => .inl x.1) (fun e => e.elim Or.inr slot_held)

def FullEnvironment.expanded {base : Addr} {s : CPU} (env : FullEnvironment base s) :
    MemorySchedule (fullScope base s).protected :=
  ⟨env.schedule.advance,fun t cpu p h => env.schedule.preserves t cpu p (full_held h)⟩

structure Inverting {base : Addr} {s : CPU} (c : Invocation base s)
    (env : FullEnvironment base s) (u : CPU) (tick : Nat) (m : Machine) : Prop where
  h : InverseEntry base s u
  basis : Basis base s
  image : InverseImage base s
  board : ScalarBoard m
  state : StateAgrees m u

variable {base : Addr} {s u out : CPU} {c : Invocation base s}
  {env : FullEnvironment base s} {tick : Nat} {m last : Machine} (a : Inverting c env u tick m)
def Inverting.child := a.h.call c a.basis a.image

include a
theorem Inverting.use (p : Addr) (hit : (FrPow.RISCV64.Inverse.scope a.child).exclusive p) :
    (fullScope base s).exclusive p := by
  change (totalStack (entered u)).Contains p ∨ (FrPow.RISCV64.resultArea (entered u)).Contains p at hit
  rw [a.h.output] at hit
  exact hit.imp (fun st => .inl (a.h.stack_inside c st)) id

noncomputable def Inverting.ambient : Ambient a.child (fullScope base s) where
  schedule := env.expanded
  machine := m
  board := a.board
  initial := a.state
  prefixPlacement := a.h.prefixPlacement c a.image
  childPlacement := a.h.placement c a.image
  ram := fun p h => env.ram p (full_held h)
  held := by
    rintro p (static | used)
    · have h : staticRegion base s p := static.elim
        (immutable_hit (suffix_immutable inverse_suffix)) (fun k => a.h.shared k)
      exact promoted_held (.inl (static_held h))
    · exact .inr (a.use _ used)
  use := a.use

def Inverting.Run (es : List (List Access)) (last : Machine) (out : CPU) :=
  Nested a.child a.ambient tick es last out

theorem Inverting.run :
    ∃ n out, a.Run (BatchInverse.RISCV64.Inversion.trace a.child) n out :=
  nested a.child a.ambient tick

theorem Inverting.pair {t v : CPU} {d : Invocation base t} {e : FullEnvironment base t}
    {n : Nat} {z : Machine} (b : Inverting d e v n z)
    (sp : s.reg 2#5 = t.reg 2#5)
    (src : shiftInput s = shiftInput t) (dst : inverseSlot s = inverseSlot t) :
    ∃ l r x y es, a.Run es l x ∧ b.Run es r y ∧ es.length ≤ FrPow.RISCV64.Inverse.stepBound := by
  have shared := BatchInverse.RISCV64.Inversion.child_public a.child b.child
    (a.h.stack.trans ((congrArg (· - 112#64) sp).trans b.h.stack.symm))
    (a.h.src.trans ((congrArg Region.base src).trans b.h.src.symm))
    (a.h.dst.trans ((congrArg Region.base dst).trans b.h.dst.symm))
    (a.h.link.trans b.h.link.symm)
  obtain ⟨l,x,left⟩ := a.run
  obtain ⟨r,y,right⟩ := b.run
  rw [← BatchInverse.RISCV64.Inversion.public_trace a.child b.child shared] at right
  exact ⟨l,r,x,y,_,left,right,BatchInverse.RISCV64.Inversion.bound a.child⟩

attribute [local irreducible] Crypto.Kzg.FrPow.RISCV64.serial

variable {es : List (List Access)} (run : a.Run es last out)
include run
theorem Inverting.Run.factor :
    residue out.mem (inverseSlot s).base = inverseShift (residue s.mem (shiftInput s).base) := by
  have input : residue u.mem (u.reg 10#5) =
      encodeValue (decodeValue (residue s.mem (shiftInput s).base)) := by
    rw [a.h.src,encode_decodeValue _ a.basis.canonical]
    exact congrArg Crypto.P256.ModAdd.Words.value (a.h.block c input_listed (by rfl))
  have answer := BatchInverse.RISCV64.Inversion.value a.child _ input
  change residue (BatchInverse.RISCV64.Inversion.result a.child).mem (u.reg 11#5) = _ at answer
  rw [a.h.dst] at answer
  refine Eq.trans ?_ answer
  apply factor_kept (c.poolValid _ factor_listed) (by rfl)
  intro p hit
  exact (run.agree.memory p (.inr (.inr hit))).symm

theorem Inverting.Run.kept_at (p : Addr) (held : (scope base s).protected p)
    (st : ¬(totalStack (entered u)).Contains p) (slot : ¬(inverseSlot s).Contains p) :
    out.mem.cells p = u.mem.cells p := by
  have other : ¬Region.Contains ⟨u.reg 11#5,32⟩ p := by rw [a.h.dst]; exact slot
  exact (run.agree.memory p (promoted_held held)).symm.trans (BatchInverse.RISCV64.Inversion.frame a.child p st other)

theorem Inverting.Run.fixed {p : Addr} (hit : staticRegion base s p) :
    out.mem.cells p = s.mem.cells p := by
  have k := static_held hit

  exact (run.kept_at a p (.inl k) (fun st => c.stackFixed p (a.h.stack_inside c st) k)
    (fun slot => a.basis.disjoint p slot hit)).trans (a.h.fixed p k)

theorem Inverting.Run.saved {p : Addr} (hit : (saves s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.kept_at a p (.inr (.inl (c.saves_inside p hit))) (a.h.stack_away c hit)
    (fun slot => c.stackFixed p (c.saves_inside p hit) (.inr (.inr (.inr ⟨_,factor_listed,slot⟩))))

theorem Inverting.Run.scaled :
    ScaledInput (poly s) (table s) (shiftInput s) (inverseSlot s) s.mem out.mem := by
  refine ⟨answer_of_cells c.polyValid c.tableValid a.h.answer.coefficients a.h.answer.roots ?_,run.factor a⟩
  intro p hit

  refine run.kept_at a p (.inr (.inr hit.symm)) ?_ ?_
  · exact fun st => hit.elim (fun data => c.stackPoly p ⟨a.h.stack_inside c st,data⟩)
      (fun table => c.stackTable p ⟨a.h.stack_inside c st,table⟩)
  · exact fun slot => hit.elim (fun data => c.polyFixed p data (.inr (.inr (.inr ⟨_,factor_listed,slot⟩))))
      (fun table => c.tableFixed p table (.inr (.inr (.inr ⟨_,factor_listed,slot⟩))))

end Crypto.Kzg.Interpolate.RISCV64
