import Proofs.BlsG2Add.ARMCallTrace
import Proofs.BlsG2Double.ARMPlatform

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay call_state)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.BlsG2Double.ARM64 (childCount transcript_count)

abbrev keepPlatform : Nat → Bool := fun i => i == 18

private theorem restrict_frame {s t : State} (h : RegisterFrame protectedRegister s t) :
    RegisterFrame keepPlatform s t :=
  ⟨fun i test => h.regs i (by simp [protectedRegister,(beq_iff_eq.mp test)]),
    h.vectors,h.fpsr,h.threadPointer⟩

private theorem frames {image : Arm64.Program} {s t : State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (r : Replay image s code events t)
    (safe : code.all (preservesRegisters keepPlatform) = true) :
    RegisterFrame keepPlatform s t := by
  induction r with
  | nil => exact RegisterFrame.refl _ _
  | @step s t i tail events _ _ _ _ ih =>
    simp only [List.all_cons,Bool.and_eq_true] at safe
    exact (instruction_register_frame _ s i safe.1).trans (ih safe.2)

private theorem branch_frame (s : State) (delta : Word) :
    RegisterFrame keepPlatform s (Crypto.ChaCha20.ARM64.execute (.bl delta) s) := by
  rw [call_state]
  refine ⟨?_,rfl,rfl,rfl⟩
  intro r test
  have h : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp test)
  subst r
  rfl

private theorem stage_frames {base : Word} {initial s t : State} {plan : List (Stage × Nat)}
    {events : List InstructionObservation} (r : StagesReplay base initial plan s events t) :
    RegisterFrame keepPlatform s t := by
  induction r with
  | nil => exact RegisterFrame.refl _ _
  | @cons stage offset plan s t head tail _ _ stageRun _ ih =>
    obtain ⟨_,_,prep,_,_⟩ := stageRun.fragments
    have ok : (arguments stage).all (preservesRegisters keepPlatform) = true := by
      rcases stage with ⟨op,i,a,b⟩
      by_cases unary : (Stage.mk op i a b).callee = .square <;>
        cases a <;> cases b <;> simp only [arguments,unary,if_true,if_false] <;> rfl
    exact ((frames prep ok).trans ((branch_frame _ _).trans (restrict_frame stageRun.frame))).trans ih

private theorem selection_frames {base : Word} {s : State} {n : Nat}
    {events : List InstructionObservation} (r : SelectRoute base s n events) :
    RegisterFrame keepPlatform s (selectedStates s n) := by
  induction r with
  | nil => exact RegisterFrame.refl _ _
  | snoc _ one ih => exact ih.trans (frames one (by decide +kernel))

theorem call_platform {base : Word} {c : Invocation base} {s : State}
    {events : List InstructionObservation} (r : CallRoute c s events) :
    RegisterFrame keepPlatform c.cpu s := by
  obtain ⟨u,d,_,_,_,_,_,_,_,_,arithmetic,setup,_,dbl,_,ident,emit,_,finish,_⟩ := r.phases
  obtain ⟨_,w,_,_,_,_,capture,projected,_,comparison,generic,_,rfl,_⟩ := arithmetic.path
  obtain ⟨_,_,fill,mask,_⟩ := emit.parts
  have proof := (frames capture (by decide +kernel)).trans (stage_frames projected)
  have proof := proof.trans (frames comparison (by decide +kernel))
  have proof := proof.trans (stage_frames generic)
  have proof := proof.trans (frames setup (by decide +kernel))
  have proof := proof.trans (branch_frame (beforeDouble u) (BitVec.ofInt 64 (arm64DoubleDelta - 824)))
  have proof := proof.trans dbl.platform
  have proof := proof.trans (frames ident (by decide +kernel))
  have proof := proof.trans (frames fill (by decide +kernel))
  have proof := proof.trans (selection_frames mask)
  exact proof.trans (frames finish (by decide +kernel))

def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,_) :: tail => (arguments stage).length + 1 + childCount stage.callee + stageCount tail

private theorem child_count {base : Word} {s t : State} {callee : BlsG2Double.Callee}
    {events : List InstructionObservation} (r : ChildTrace base s t callee events) :
    events.length = childCount callee := by
  cases r with
  | add _ _ run => exact run.count
  | sub _ _ run => exact run.count
  | mul run => exact run.event_count
  | square _ _ run => exact BlsFp2SquareStandard.ARM64.call_length run

private theorem stage_count {base : Word} {initial s t : State} {plan : List (Stage × Nat)}
    {events : List InstructionObservation} (r : StagesReplay base initial plan s events t) :
    events.length = stageCount plan := by
  induction r with
  | nil => rfl
  | cons _ _ step _ ih =>
    obtain ⟨_,_,front,child,rfl⟩ := step.fragments
    simp only [List.length_append,List.length_singleton,front.event_count,child_count child,ih,stageCount]

private theorem selection_count {base : Word} {s : State} {n : Nat}
    {events : List InstructionObservation} (r : SelectRoute base s n events) :
    events.length = n * cycle.length := by
  induction r with
  | nil => rfl
  | snoc _ one ih => rw [List.length_append,ih,one.event_count,Nat.succ_mul]

def stepsBound : Nat := ((capture.length + stageCount projectionSites) + compareCode.length) + stageCount genericSites
  + (doubleArguments.length+1) + BlsG2Double.ARM64.stepsBound + identityCode.length
  + (selectArgs.length+36 * cycle.length) + release.length

theorem call_count {base : Word} {c : Invocation base} {s : State} {events : List InstructionObservation}
    (r : CallRoute c s events) : events.length = stepsBound := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,arithmetic,setup,child,_,_,ident,emit,_,finish,rfl⟩ := r.phases
  obtain ⟨_,_,_,_,_,_,capture,projected,_,comparison,generic,_,_,rfl⟩ := arithmetic.path
  obtain ⟨_,_,fill,mask,rfl⟩ := emit.parts
  simp only [stepsBound,List.length_append,List.length_singleton,capture.event_count,stage_count projected,
    comparison.event_count,stage_count generic,setup.event_count,transcript_count child,ident.event_count,
    fill.event_count,selection_count mask,finish.event_count]

end Crypto.BlsG2Add.ARM64
