import Proofs.KzgInterpolate.X86InverseSerial

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5500
namespace Crypto.Kzg.Interpolate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encode_decodeValue)
open Crypto.Kzg.FrPow.X86_64 (totalStack)

open X86
open Crypto.X86_64 (byteView Event ReportedAccess)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
abbrev FullEnvironment (profile : Profile) (base : Val) (s : Cpu) :=
  Crypto.X86_64.Environment (fullScope profile base s)

def restrictEnv {profile : Profile} {base : Val} {s : Cpu} (env : FullEnvironment profile base s) :
    Crypto.X86_64.Environment (scope profile base s) where
  memory := env.memory
  event := env.event
  keeps := fun t u p hit => env.keeps t u p (promoted_held hit)
  permitted := by
    intro t u
    obtain ⟨a,b,c,d⟩ := env.permitted t u
    exact ⟨fun p hit => a p (.inl hit),fun p hit => b p (promoted_held hit),
      fun p hit => c p (promoted_held hit),fun p hit => d p (promoted_held hit)⟩

structure Inverting {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s)
    (env : FullEnvironment profile base s) (u : Cpu) (tick : Nat) : Prop where
  h : InverseEntry profile base s u
  basis : Basis profile base s
  image : InverseImage c

variable {profile : Profile} {base : Val} {s u out : Cpu} {c : Invocation profile base s}
  {env : FullEnvironment profile base s} {tick : Nat} (a : Inverting c env u tick)

def Inverting.child := a.h.call c a.basis a.image

def Inverting.Run (es : List Event) (out : Cpu) :=
  BatchInverse.X86_64.Inversion.Nested a.child env tick es out

include a
theorem Inverting.run :
    ∃ out, a.Run (BatchInverse.X86_64.Inversion.trace a.child) out := by
  have grant : ScopedAuthority (fullScope profile base s) (fullAuthority c) :=
    ⟨fun p x => promoted_held (c.permissions.read p x),
      fun p x => Or.imp (c.permissions.write p) id x,
      fun p x => promoted_held (c.permissions.exec p x)⟩
  exact BatchInverse.X86_64.Inversion.nested a.child env tick grant

theorem Inverting.pair {t v : Cpu} {d : Invocation profile base t} {e : FullEnvironment profile base t}
    {n : Nat} (b : Inverting d e v n)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (src : shiftInput s = shiftInput t) (dst : inverseSlot s = inverseSlot t) :
    ∃ x y es, a.Run es x ∧ b.Run es y ∧ es.length ≤ FrPow.X86_64.Inverse.stepBound := by
  have shared := BatchInverse.X86_64.Inversion.child_public a.child b.child
    (a.h.stack.trans ((congrArg (· - 64#64) sp).trans b.h.stack.symm))
    (a.h.src.trans ((congrArg Region.base src).trans b.h.src.symm))
    (a.h.dst.trans ((congrArg Region.base dst).trans b.h.dst.symm))
    (a.h.link.trans b.h.link.symm)
  obtain ⟨x,left⟩ := a.run
  obtain ⟨y,right⟩ := b.run
  rw [← BatchInverse.X86_64.Inversion.public_trace a.child b.child shared] at right
  exact ⟨x,y,_,left,right,BatchInverse.X86_64.Inversion.bound a.child⟩

variable {es : List Event} (run : a.Run es out)
include run
theorem Inverting.Run.factor :
    residue (byteView out.mem) (inverseSlot s).base = inverseShift (residue (byteView s.mem) (shiftInput s).base) := by
  have input : residue (byteView u.mem) (u.regs.get .rdi) =
      encodeValue (decodeValue (residue (byteView s.mem) (shiftInput s).base)) := by
    rw [a.h.src,encode_decodeValue _ a.basis.canonical]
    exact congrArg Crypto.P256.ModAdd.Words.value (a.h.block c input_listed (by rfl))
  have answer := BatchInverse.X86_64.Inversion.value a.child _ input
  change residue (byteView (BatchInverse.X86_64.Inversion.result a.child).mem) (u.regs.get .rsi) = _ at answer
  rw [a.h.dst] at answer
  refine Eq.trans ?_ answer
  apply factor_kept (c.fixedValid _ factor_listed) (by rfl)
  intro p hit
  exact same_cell_of_read (run.cells p (.inr (.inr hit)))

theorem Inverting.Run.kept_at (p : Val) (held : (scope profile base s).protected p)
    (st : ¬(totalStack (forward profile base u)).Contains p) (slot : ¬(inverseSlot s).Contains p) :
    out.mem.read p = u.mem.read p := by
  have other : ¬Region.Contains ⟨u.regs.get .rsi,32⟩ p := by rw [a.h.dst]; exact slot
  exact run.kept p (promoted_held held) st other

theorem Inverting.Run.fixed {p : Val} (hit : staticRegion profile base s p) :
    out.mem.read p = s.mem.read p := by
  have k := static_held hit
  obtain ⟨r,l,h⟩ := static_held hit
  exact (run.kept_at a p (.inl k) (fun st => c.frameFixed _ l p ⟨a.h.stack_inside c st,h⟩)
    (fun slot => a.basis.disjoint p slot hit)).trans (a.h.fixed p k)

theorem Inverting.Run.saved {p : Val} (hit : (outerSaves s).Contains p) :
    out.mem.read p = u.mem.read p :=
  run.kept_at a p (.inr (.inl (c.outer_saves_inside p hit))) (a.h.stack_away c hit)
    (fun slot => c.frameFixed _ factor_listed p ⟨c.outer_saves_inside p hit,slot⟩)

theorem Inverting.Run.scaled :
    ScaledInput (poly s) (table s) (shiftInput s) (inverseSlot s) (byteView s.mem) (byteView out.mem) := by
  refine ⟨answer_of_cells c.polyValid c.tableValid a.h.answer.coefficients a.h.answer.roots ?_,run.factor a⟩
  intro p hit
  apply same_cell_of_read
  refine run.kept_at a p (.inr (.inr hit.symm)) ?_ ?_
  · exact fun st => hit.elim (fun data => c.stackPoly p ⟨a.h.stack_inside c st,data⟩)
      (fun table => c.frameTable p ⟨a.h.stack_inside c st,table⟩)
  · exact fun slot => hit.elim (fun data => c.polyFixed _ factor_listed p ⟨data,slot⟩)
      (fun table => c.tableFixed _ factor_listed p ⟨table,slot⟩)

end Crypto.Kzg.Interpolate.X86_64
