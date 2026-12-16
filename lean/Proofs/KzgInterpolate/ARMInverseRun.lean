import Proofs.KzgInterpolate.ARMInverseSerial
import Proofs.KzgInterpolate.ARMInverseCall

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation observedAccessEvent projection_read64)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Kzg.FrInverse.Qualified.ARM64 (entered)
open Crypto.Kzg.FrInverse.Qualified.ARM64.Interpolation (Owned paired)
open Crypto.Kzg.FrPow.ARM64 (scratchRegion resultRegion FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encode_decodeValue)
open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_permissions schedule_readable)

abbrev FullEnvironment (base : Word) (s : State) := BorrowEnvironment (fullScope base s) (fun _ => True)

def FullEnvironment.restrict {base : Word} {s : State} (env : FullEnvironment base s) : Environment base s where
  advance := env.advance
  event := env.event
  cpu := env.cpu
  cells := fun t u e p hit => env.cells t u e p (promoted_held hit)
  accesses := by
    intro t u e
    obtain ⟨a,b,c,d⟩ := env.accesses t u e
    exact ⟨fun p hit => a p (.inl hit),fun p hit => b p (promoted_held hit),
      fun p hit => c p (promoted_held hit),fun p hit => d p (promoted_held hit)⟩

structure Inverting {base : Word} {s : State} (c : Invocation base s) (env : FullEnvironment base s)
    (u : State) (tick : Nat) (m : BitVec 32) : Prop where
  h : InverseEntry base s u
  basis : Basis base s
  image : InverseImage base s

variable {base : Word} {s u out : State} {c : Invocation base s} {env : FullEnvironment base s}
  {tick : Nat} {m : BitVec 32} (a : Inverting c env u tick m)

def Inverting.child := a.h.call c a.basis a.image

structure Inverting.Run (a : Inverting c env u tick m) (es : List InstructionObservation) (out : State) : Prop where
  path : LinkedSchedule (FrInverse.Qualified.ARM64.imageAt (invertBase base)) env tick u es out
  framed : FramedSchedule (FrInverse.Qualified.ARM64.imageAt (invertBase base)) env modelStep
    (modelEnvironment env) tick ⟨u,m⟩ es ⟨out,m⟩
  pc : out.pc = base + 100#64
  stack : out.sp = localStack s
  live : out.status = .Running
  vals : out.readReg64 .x19 = (poly s).base
  roots : out.readReg64 .x20 = (table s).base
  platform : FixedCPU u out
  factor : residue out.mem (inverseSlot s).base = inverseShift (residue s.mem (shiftInput s).base)
  kept : ∀ p, (scope base s).protected p → ¬(scratchRegion (entered u)).Contains p →
    ¬(inverseSlot s).Contains p → out.mem.cells p = u.mem.cells p
  access : ∀ e ∈ es, CallAccess (fullScope base s) (observedAccessEvent e)

include a
theorem Inverting.share (p : Word) (hit : (FrInverse.Qualified.ARM64.scope a.child).shared p) :
    (fullScope base s).shared p := by
  have h : staticRegion base s p := hit.elim
    (immutable_hit (suffix_immutable inverse_suffix)) (fun k => a.h.shared k)
  exact ⟨static_held h,fun slot => a.basis.disjoint p slot h⟩

theorem Inverting.use (p : Word) (hit : (FrInverse.Qualified.ARM64.scope a.child).exclusive p) :
    (fullScope base s).exclusive p := by
  change (scratchRegion (entered u)).Contains p ∨ (resultRegion (entered u)).Contains p at hit
  rw [a.h.output] at hit
  exact hit.imp (fun st => .inl (a.h.stack_inside c st)) id

theorem Inverting.value :
    residue (BatchInverse.ARM64.Inversion.result a.child).mem (inverseSlot s).base =
      inverseShift (residue s.mem (shiftInput s).base) := by
  have input : residue u.mem (u.readReg64 .x0) =
      encodeValue (decodeValue (residue s.mem (shiftInput s).base)) := by
    rw [a.h.src,encode_decodeValue _ a.basis.canonical]
    exact congrArg Crypto.P256.ModAdd.Words.value (a.h.block c input_listed (by rfl))
  rw [← a.h.dst]
  exact BatchInverse.ARM64.Inversion.value a.child _ input

theorem Inverting.transport {es : List InstructionObservation} {serial t : State}
    (path : LinkedSchedule (FrInverse.Qualified.ARM64.imageAt (invertBase base)) env tick u es t)
    (cpu : CPUProjection serial = CPUProjection t)
    (cells : Crypto.ARM64.Imported.SameCellsOn (fullScope base s).protected serial.mem t.mem)
    (ret : BatchInverse.ARM64.ChildReturn u serial) (frozen : FixedCPU u serial)
    (value : residue serial.mem (inverseSlot s).base = inverseShift (residue s.mem (shiftInput s).base))
    (frame : ∀ p, ¬(scratchRegion (entered u)).Contains p → ¬Region.Contains ⟨u.readReg64 .x1,32⟩ p →
      serial.mem.cells p = u.mem.cells p)
    (safe : ∀ e ∈ es, CallAccess (fullScope base s) (observedAccessEvent e)) : a.Run es t := by
  refine ⟨path,lift_schedule path m,(congrArg State.pc cpu).symm.trans (ret.pc.trans a.h.link),
    (congrArg State.sp cpu).symm.trans (ret.stack.trans a.h.stack),(congrArg State.status cpu).symm.trans ret.live,
    (congrArg (·.readReg64 .x19) cpu).symm.trans (ret.dest.trans a.h.vals),
    (congrArg (·.readReg64 .x20) cpu).symm.trans (ret.source.trans a.h.roots),
    frozen.trans (FixedCPU.of_projection cpu),?_,?_,safe⟩
  · refine Eq.trans ?_ value
    exact factor_kept (c.fixedValid _ factor_listed) (by rfl) (fun p hit => (cells p (.inr (.inr hit))).symm)
  · intro p held st slot
    have other : ¬Region.Contains ⟨u.readReg64 .x1,32⟩ p := by rw [a.h.dst]; exact slot
    exact (cells p (promoted_held held)).symm.trans (frame p st other)

omit a in
theorem inverse_frozen {loc : Word} (child : FrInverse.Qualified.ARM64.Invocation loc) :
    FixedCPU child.cpu (BatchInverse.ARM64.Inversion.result child) := by
  have k := child.child.execute.abi
  have before : FixedCPU child.cpu child.child.cpu := by
    rw [child.childCPU]
    exact ⟨rfl,rfl,rfl,rfl⟩
  exact before.trans ⟨congrFun k.nonvolatile 0,k.vectors,k.fpsr,k.threadPointer⟩

theorem Inverting.run {es : List InstructionObservation} (own : Owned a.child es) :
    ∃ out, a.Run es out := by
  have safe : ∀ e ∈ es, CallAccess (fullScope base s) (observedAccessEvent e) :=
    fun e he => widen_access a.share a.use (own.access e he)
  obtain ⟨t,path,cpu,cells⟩ := own.path.scheduled_owned env safe tick u rfl (fun _ _ => rfl)
  have ret := BatchInverse.ARM64.Inversion.returned a.child
  exact ⟨t,a.transport (serial := BatchInverse.ARM64.Inversion.result a.child) path cpu cells ret
    (inverse_frozen a.child) a.value (BatchInverse.ARM64.Inversion.frame a.child) safe⟩

theorem Inverting.pair {t v : State} {d : Invocation base t} {e : FullEnvironment base t}
    {n : Nat} {z : BitVec 32} (b : Inverting d e v n z)
    (sp : s.sp = t.sp) (src : shiftInput s = shiftInput t) (dst : inverseSlot s = inverseSlot t) :
    ∃ x y es, a.Run es x ∧ b.Run es y ∧ es.length ≤ FrInverse.Qualified.ARM64.stepBound := by
  obtain ⟨es,bound,left,right⟩ := paired a.child b.child
    (a.h.stack.trans ((congrArg (· - 96#64) sp).trans b.h.stack.symm))
    (a.h.src.trans ((congrArg Region.base src).trans b.h.src.symm))
    (a.h.dst.trans ((congrArg Region.base dst).trans b.h.dst.symm))
    (a.h.link.trans b.h.link.symm)
  obtain ⟨x,l⟩ := a.run left
  obtain ⟨y,r⟩ := b.run right
  exact ⟨x,y,es,l,r,bound⟩

variable {es : List InstructionObservation} (run : a.Run es out)
include run
theorem Inverting.Run.fixed {p : Word} (hit : staticRegion base s p) :
    out.mem.cells p = s.mem.cells p := by
  obtain ⟨r,l,h⟩ := static_held hit
  exact (run.kept p (.inl ⟨_,l,h⟩) (fun st => c.stackFixed _ l p ⟨a.h.stack_inside c st,h⟩)
    (fun slot => a.basis.disjoint p slot hit)).trans (a.h.fixed p ⟨_,l,h⟩)

theorem Inverting.Run.saved {p : Word} (hit : (savedArea s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.kept p (.inr (.inl (c.saved_inside p hit))) (a.h.stack_away c hit)
    (fun slot => c.stackFixed _ factor_listed p ⟨c.saved_inside p hit,slot⟩)

theorem Inverting.Run.scaled :
    ScaledInput (poly s) (table s) (shiftInput s) (inverseSlot s) s.mem out.mem := by
  refine ⟨answer_of_cells c.polyValid c.tableValid a.h.answer.coefficients a.h.answer.roots ?_,run.factor⟩
  intro p hit
  refine run.kept p (.inr (.inr hit.symm)) ?_ ?_
  · exact fun st => hit.elim (fun data => c.stackPoly p ⟨a.h.stack_inside c st,data⟩)
      (fun table => c.stackTable p ⟨a.h.stack_inside c st,table⟩)
  · exact fun slot => hit.elim (fun data => c.polyFixed _ factor_listed p ⟨data,slot⟩)
      (fun table => c.tableFixed _ factor_listed p ⟨table,slot⟩)

end Crypto.Kzg.Interpolate.ARM64
