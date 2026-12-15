import Proofs.BlsFinalExponentiation.ARMClip
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (values element)
open Crypto.BlsFp12Mul.ARM64 (view view_mem readFp6_view restore_linked_path)
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)
open Crypto.HMACSHA256 (BorrowedNative)
open Arm64 (State)

variable {base : Word}

def Environment (c : Invocation base) := BorrowEnvironment (scope c) (fun _ => True)

structure Result (c : Invocation base) (t : State) : Prop where
  outcome : Outcome (buffers c.cpu c.size) c.cpu.mem t.mem (t.readReg64 .x0)
  abi : ModeledCPUABI c.cpu t
  pc : t.pc = c.cpu.readReg64 .lr
  live : t.status = .Running
  frame : ∀ p, (scope c).protected p → ¬(scope c).exclusive p → t.mem.cells p = c.cpu.mem.cells p

def Scheduled (c : Invocation base) (env : Environment c)
    (events : List InstructionObservation) (out : State) : Prop :=
  Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu,fpcr⟩ events ⟨out,fpcr⟩) ∧
    ∃ serialOut, LinkedExecution base c.cpu events serialOut ∧
      ∀ p, ¬(scope c).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p

private theorem owned_cell (s : State) {sc : BorrowScope} (p : Address) (own : sc.exclusive p) :
    (view sc s).mem.cells p = s.mem.cells p := by
  classical
  have held : sc.protected p := .inr own
  simp only [view_mem, BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm,
    if_pos held, decide_eq_true own, Bool.and_true]
  cases s.mem.cells p with
  | none => rfl
  | some pair =>
    rcases pair with ⟨flags,byte⟩
    cases flags <;> rfl

theorem restore_outcome (c : Invocation base) {serial out : State}
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (scope c).protected serial.mem out.mem)
    (h : NativeResult (clipped c) (view (scope c) serial)) :
    Outcome (buffers c.cpu c.size) c.cpu.mem out.mem (out.readReg64 .x0) := by
  have reg : out.readReg64 .x0 = serial.readReg64 .x0 := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 .x0) cpu).symm
  obtain ⟨statusEq,ok,short⟩ := h.outcome
  refine ⟨reg.trans statusEq,?_,?_⟩
  · intro fits
    have eq := ok fits
    change values (view (scope c) serial).mem (buffers c.cpu c.size).dst =
      reference (element (view (scope c) c.cpu).mem (buffers c.cpu c.size).src) at eq
    simp only [view_mem,values,element,readFp6_view] at eq
    exact (values_agree c.valid.destination (fun p hit => (cells p (.inr (.inr (.inl hit)))).symm)).trans eq
  · intro tooSmall p hit
    have own : (scope c).exclusive p := .inr hit
    refine (cells p (.inr own)).symm.trans ?_
    have same := short tooSmall p hit
    change (view (scope c) serial).mem.cells p = (view (scope c) c.cpu).mem.cells p at same
    rwa [owned_cell _ _ own,owned_cell _ _ own] at same

theorem restore_abi (c : Invocation base) {s t : State}
    (project : CPUProjection s = CPUProjection t) (h : NativeResult (clipped c) s) :
    ModeledCPUABI c.cpu t := by
  have reg (r : Arm64.Reg) : t.readReg64 r = s.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun q : State => q.readReg64 r) project).symm
  refine ⟨?_,(congrArg State.sp project).symm.trans h.stack,
    (congrArg State.vregs project).symm.trans h.platform.vectors,
    (congrArg State.fpsr project).symm.trans h.platform.fpsr,
    (congrArg State.tpidrEl0 project).symm.trans h.platform.thread⟩
  funext i
  refine (reg _).trans ?_
  fin_cases i
  · exact h.platform.register
  · exact h.saved 2
  · exact h.saved 3
  · exact h.saved 4
  · exact h.saved 5
  · exact h.saved 6
  · exact h.saved 7
  · exact h.saved 8
  · exact h.saved 9
  · exact h.saved 10
  · exact h.saved 11
  · exact h.saved 0
  · exact h.saved 1

theorem realize (c : Invocation base) (env : Environment c) {s : State} {events : List InstructionObservation}
    (walk : LinkedExecution base (clipped c).cpu events s) (result : NativeResult (clipped c) s) :
    ∃ out, Scheduled c env events out ∧ Result c out ∧
      ∀ event ∈ events, CallAccess (scope c) (observedAccessEvent event) := by
  have rights := walk.borrowed_accesses (clipped_permissions c)
  obtain ⟨serial,path,endpoint,frame⟩ :=
    restore_linked_path walk c.cpu (show (clipped c).cpu = view (scope c) c.cpu from rfl)
  obtain ⟨out,run,cpu,cells⟩ := path.scheduled_owned env rights 0 c.cpu rfl (fun _ _ => rfl)
  have project : CPUProjection s = CPUProjection out := by rw [endpoint]; exact cpu
  exact ⟨out,⟨run,scheduledFPCR run,serial,path,frame⟩,
    ⟨restore_outcome c cpu cells (endpoint ▸ result),restore_abi c project result,
      (congrArg State.pc project).symm.trans result.pc,(congrArg State.status project).symm.trans result.live,
      fun p own away => (cells p own).symm.trans (frame p away)⟩,rights⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun c => scope c
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun c env events out => Scheduled c env events out
  costed := fun c env _ events out cost => Scheduled c env events out ∧ cost = events.length
  samePublic := fun c d => SamePublic c d

namespace bls_final_exponentiation

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_,_,events,bound,walk,_,result,_⟩ :=
      paired (clipped c) (clipped c) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨out,run,done,rights⟩ := realize c env walk result
    exact ⟨out,events,run,bound,done,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ rights e he⟩
  · intro base c d envC envD same _
    obtain ⟨_,_,events,_,p,q,x,y⟩ := paired (clipped c) (clipped d)
      ⟨same.stack,same.link,same.src,same.work,same.result,same.size⟩
    obtain ⟨u,one,_,_⟩ := realize c envC p x
    obtain ⟨v,two,_,_⟩ := realize d envD q y
    exact ⟨u,v,events,events.length,⟨one,rfl⟩,⟨two,rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_final_exponentiation

end Crypto.BlsFinalExponentiation.ARM64
