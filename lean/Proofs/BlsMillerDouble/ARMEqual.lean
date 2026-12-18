import Proofs.BlsMillerDouble.ARMSerial
import Proofs.BlsMiller.ARMView
import Proofs.BlsMiller.ARMFPCR
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1750000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsMiller (Inputs)
open Crypto.BlsMiller.ARM64 (Path scopeAt scheduledFPCR FramedSchedule framedStep framedAmbient
  view_original view_value output_agrees)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)
open Crypto.BlsG2Double (pointValue)
open Arm64 (State)

def scope (base : Word) (s : State) := scopeAt false base (locations s) 864
noncomputable def clip (base : Word) (s : State) := view (scope base s) s

structure Caller (base : Word) where
  cpu : State
  entry : Entry base cpu
  inputs : Inputs (locations cpu) cpu.mem
  link : (cpu.readReg64 .lr).toNat % 4 = 0

def Caller.Environment {base : Word} (c : Caller base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

theorem Caller.clipped {base : Word} (c : Caller base) : Entry base (clip base c.cpu) :=
  ⟨c.entry.ctx.clip,c.entry.aligned,c.entry.live,c.entry.pc⟩

def Execution {base : Word} (c : Caller base) (env : c.Environment) (es : List InstructionObservation)
    (out : State) : Prop :=
  Crypto.ARM64.Linked.LinkedSchedule (Crypto.BlsMiller.ARM64.program false base) env 0 c.cpu es out ∧
  (∀ fpcr, FramedSchedule false base env framedStep (framedAmbient env) 0
    ⟨c.cpu,fpcr⟩ es ⟨out,fpcr⟩) ∧
  ∃ physical, Path false base c.cpu es physical ∧ Outcome c.cpu physical ∧
    ∀ p, ¬(scope base c.cpu).exclusive p → physical.mem.cells p = c.cpu.mem.cells p

structure Result {base : Word} (c : Caller base) (out : State) : Prop where
  outcome : Outcome c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem lift_outcome {base : Word} {s t : State}
    (h : Outcome (clip base s) (view (scope base s) t)) : Outcome s t := by
  have orig := view_original (scope base s) s (locations s)
  have line := h.line
  have point := h.point
  change pointValue _ (locations s).line = (result (locations s) (view (scope base s) s).mem).line at line
  change pointValue _ (locations s).t = (result (locations s) (view (scope base s) s).mem).point at point
  rw [view_value,orig.double] at line point
  exact ⟨h.status,h.link,h.live,modeled_abi_of_projection s (clip base s) (view (scope base s) t) t rfl rfl h.abi,line,point⟩

theorem move_outcome {base : Word} {s t : State} (c : Caller base)
    (h : Outcome c.cpu s) (cpu : CPUProjection s = CPUProjection t)
    (agr : SameCellsOn (scope base c.cpu).protected s.mem t.mem)
    (frame : ∀ p, ¬(scope base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p) :
    Result c t := by
  have reg (r : Arm64.Reg) : t.readReg64 r = s.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun u : State => u.readReg64 r) cpu).symm
  have valid := c.entry.ctx.bounds.space.valid
  refine ⟨⟨(reg _).trans h.status,(congrArg State.pc cpu).symm.trans h.link,
      (congrArg State.status cpu).symm.trans h.live,
      modeled_abi_of_projection c.cpu c.cpu s t rfl cpu h.abi,?_,?_⟩,
    fun p held away => (agr p held).symm.trans (frame p away)⟩
  · exact (output_agrees (scope := scope base c.cpu) agr (valid.valid .line)
      (fun _ hit => .inr (.inr (.inl hit)))).trans h.line
  · exact (output_agrees (scope := scope base c.cpu) agr (valid.valid .state)
      (fun _ hit => .inr (.inl hit))).trans h.point

theorem execute_call {base : Word} (c : Caller base) (env : c.Environment) :
    ∃ final es, Execution c env es final ∧ Result c final ∧ Transcript base (clip base c.cpu) es ∧
      ∀ e ∈ es, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  have orig := view_original (scope base c.cpu) c.cpu (locations c.cpu)
  obtain ⟨localOut,es,path,res,record⟩ := serial c.clipped (orig.inputs c.inputs)
  have rights := path.borrowed_accesses (view_scoped (scope base c.cpu) c.cpu.mem)
  obtain ⟨physical,raw,viewed,unchanged⟩ :=
    restore_linked_path (scope := scope base c.cpu) path c.cpu rfl
  rw [viewed] at res
  have value := lift_outcome (s := c.cpu) (t := physical) res
  obtain ⟨actual,walk,cpu,memory⟩ := raw.scheduled_owned env rights 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨actual,es,⟨walk,scheduledFPCR walk,physical,raw,value,unchanged⟩,
    move_outcome c value cpu memory unchanged,record,rights⟩

theorem clip_flag (base : Word) (s : State) :
    infinity (locations (clip base s)) (clip base s).mem = infinity (locations s) s.mem :=
  (view_original (scope base s) s (locations s)).infinity

theorem clip_count (base : Word) (s : State) : traceBound (clip base s) = traceBound s := by
  rw [traceBound,clip_flag,traceBound]

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => Result c
  stepBound := fun c => traceBound c.cpu
  scheduled := Execution
  costed := fun c env profile es out cost => Execution c env es out ∧ cost = (es.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_miller_double

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out,es,walk,res,record,rights⟩ := execute_call c env
    exact ⟨out,es,walk,(record.count.trans (clip_count base c.cpu)).le,res,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ rights e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA,es,walkA,_,left,_⟩ := execute_call a envA
    obtain ⟨outB,fs,walkB,_,right,_⟩ := execute_call b envB
    change SamePublic a.cpu b.cpu at same
    have localPublic : SamePublic (clip base a.cpu) (clip base b.cpu) :=
      ⟨same.sp,same.link,same.layout,(clip_flag _ _).trans (same.route.trans (clip_flag _ _).symm)⟩
    rw [← left.public right a.clipped b.clipped localPublic] at walkB
    exact ⟨outA,outB,es,(es.map profile).sum,⟨walkA,rfl⟩,⟨walkB,rfl⟩⟩

end bls_miller_double

#print axioms Caller.clipped
#print axioms lift_outcome
#print axioms move_outcome
#print axioms execute_call
#print axioms clip_flag
#print axioms clip_count
#print axioms bls_miller_double.equal

end Crypto.BlsMillerDouble.ARM64
