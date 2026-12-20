import Proofs.KzgVerifyBlobKzgProof.ARMAmbient
import Proofs.ARM64.ImportedEntryInterference

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions acceleratedKeySHAEnvironment fetch_same_cells)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule HardwareFPCRFrames modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Wrapper.Follow (Calculation CapacityStep capacityOp Literal capacity_effect literalAccess sized)
local notation "Machine" => Crypto.ARM64.CallFrame.State

variable {base : Address} {sc : BorrowScope} {s t u : State} {e f : List InstructionObservation}

variable {r : InstructionObservation} {c : Calculation}

theorem literal_access (h : CapacityStep base c s r t) (g : ScopedPermissions sc s.mem) :
    CallAccess sc (observedAccessEvent r) := by
  have exec := fetchMem_some_canExec _ _ _ _ h.fetched
  have writes : ∀ a ∈ r.accesses, a.write = false := by
    rw [h.event]
    cases c <;> simp [literalAccess]
  refine ⟨?_,?_,fun _ hit => hit.elim,fun _ hit => hit.elim⟩
  · rintro addr (⟨j,live,rfl⟩|⟨a,inList,read,j,live,rfl⟩)
    · rw [h.event]
      exact g.execute _ ((allPerm_true_iff s.mem (·.x) s.pc 4).mp exec j live)
    · have permitted := h.allowed a inList
      simp only [DataAccess.Allowed,read,Bool.false_eq_true,if_false,Arm64.Memory.canRead,
        Bool.and_eq_true] at permitted
      exact g.read _ ((allPerm_true_iff s.mem (·.r) a.address a.bytes).mp permitted.1 j live)
  · rintro addr ⟨a,inList,write,_⟩
    exact (Bool.false_ne_true ((writes a inList).symm.trans write)).elim

private theorem sized_projection (s : State) (c : Calculation) :
    CPUProjection (Wrapper.Follow.sized c s) = Wrapper.Follow.sized c (CPUProjection s) := by
  cases s
  rfl

theorem literal_realized (h : CapacityStep base c s r t) (g : ScopedPermissions sc s.mem) :
    Realized base sc s [r] t := by
  have owned := literal_access h g
  have eq := h.effect.trans (Wrapper.Follow.capacity_effect c s h.input)
  refine ⟨g.transport (by rw [eq];exact fun _ => rfl),fun a mem => (List.mem_singleton.mp mem).symm ▸ owned,?_⟩
  intro env fp tick x cpu mem
  let y := env.advance tick x
  have proj : CPUProjection s = CPUProjection y := cpu.trans (env.cpu tick x).symm
  have cells : SameCellsOn sc.protected s.mem y.mem := fun p hp =>
    (mem p hp).trans (env.cells tick x trivial p hp)
  have pc : y.pc = s.pc := (congrArg State.pc proj).symm
  have sp : y.sp = s.sp := (congrArg State.sp proj).symm
  have instr : (imageAt base .wrapper).fetchMem y.mem y.pc = some (capacityOp c) := by
    apply fetch_same_cells (s := s) (t := y) pc h.fetched
    intro j
    apply Eq.symm
    apply cells
    have owned' := owned
    rw [h.event] at owned'
    exact owned'.1 _ (.inl ⟨j.val,j.isLt,rfl⟩)
  have input : Literal c y := by
    cases c with
    | evaluate => trivial
    | challenge =>
      have span : CellsOnRange s.mem y.mem (s.pc + 18712#64) 8 := by
        intro j hj
        apply cells
        rw [h.event] at owned
        exact owned.1 _ (.inr ⟨⟨false,s.pc + 18712#64,8⟩,List.mem_cons_self,rfl,j,hj,rfl⟩)
      rw [Literal,pc,← canRead_cells_eq _ _ _ _ span,← entry_read64_cells _ _ _ span]
      exact h.input
  have literal : CapacityStep base c y r (Wrapper.Follow.sized c y) := by
    refine ⟨(congrArg State.status proj).symm.trans h.live,by rw [pc];exact h.linked,
      instr,input,(Wrapper.Follow.capacity_effect c y input).symm,?_,?_⟩
    · rw [h.event,eq]
      simp only [Wrapper.Follow.sized,Arm64.State.setPC,Arm64.State.writeReg64,pc,sp]
    · rw [h.event]
      cases c <;> simp [literalAccess,DataAccess.Allowed]
      rw [← pc]
      exact input.1
  refine ⟨Wrapper.Follow.sized c y,.capacity (c := c) literal ?_,?_,?_⟩
  · change (⟨Wrapper.Follow.sized c y,fp⟩ : Machine) = ⟨Arm64.execInstWithSvc Arm64.noSyscalls (capacityOp c) y,fp⟩
    rw [Wrapper.Follow.capacity_effect c y input]
  · rw [eq,sized_projection,sized_projection,proj]
  · rw [eq];exact cells

#print axioms literal_access
#print axioms literal_realized

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
