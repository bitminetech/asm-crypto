import Proofs.ARM64.ImportedEntryInterference
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeLanding

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)

local notation "Machine" => Crypto.ARM64.CallFrame.State


variable {ctx : Context} {s t u : State} {e f : Log} {ops : Events}

variable {child : Extension ctx}

open Calculate (AmountStep amount amount_effect Literal sized access)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.Baseline (CallAccess)
variable {r : InstructionObservation} {b : Bool}

inductive Amount (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | load {i x y r b} (run : AmountStep b ctx.profile ctx.base
      (modelEnvironment env i x).cpu r y.cpu)
      (step : modelStep (amount b) (modelEnvironment env i x) y) : Amount ctx env i x [r] y

theorem amountAccess (h : AmountStep b ctx.profile ctx.base s r t) (g : Rights ctx s) :
    CallAccess ctx.parent (observedAccessEvent r) := by
  have exec := fetchMem_some_canExec _ _ _ _ h.fetched
  have writes : ∀ a ∈ r.accesses, a.write = false := by
    rw [h.event]
    cases b <;> simp [access]
  refine ⟨?_,?_,fun _ hit => hit.elim,fun _ hit => hit.elim⟩
  · rintro addr (⟨j,live,rfl⟩|⟨a,inList,read,j,live,rfl⟩)
    · rw [h.event]
      exact g.perm.execute _ ((allPerm_true_iff s.mem (·.x) s.pc 4).mp exec j live)
    · have permitted := h.allowed a inList
      simp only [DataAccess.Allowed,read,Bool.false_eq_true,if_false,Arm64.Memory.canRead,
        Bool.and_eq_true] at permitted
      exact g.perm.read _ ((allPerm_true_iff s.mem (·.r) a.address a.bytes).mp permitted.1 j live)
  · rintro addr ⟨a,inList,write,_⟩
    exact (Bool.false_ne_true ((writes a inList).symm.trans write)).elim

private theorem sizedProjection (s : State) (b : Bool) :
    CPUProjection (sized b s) = sized b (CPUProjection s) := by
  cases s
  rfl

theorem amountFlow (accept : Contains child (Amount ctx)) (g : Rights ctx s)
    (h : AmountStep b ctx.profile ctx.base s r t) :
    Flow ctx child s [r] t := by
  have owned := amountAccess h g
  have eq := h.effect.trans (amount_effect b s h.literal)
  have fixed : Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed true s t := by
    rw [eq]
    exact ⟨rfl,Crypto.BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩
  refine ⟨(fun _ => fixed),⟨g.perm.transport (by rw [eq];exact fun _ => rfl)⟩,
    fun a mem => (List.mem_singleton.mp mem).symm ▸ owned,?_⟩
  intro env fp tick x cpu mem
  let y := env.advance tick x
  have proj : CPUProjection s = CPUProjection y := cpu.trans (env.cpu tick x).symm
  have cells : SameCellsOn ctx.parent.protected s.mem y.mem := fun p hp =>
    (mem p hp).trans (env.cells tick x trivial p hp)
  have pc : y.pc = s.pc := (congrArg State.pc proj).symm
  have sp : y.sp = s.sp := (congrArg State.sp proj).symm
  have instr : (Calls.program ctx.profile ctx.base).fetchMem y.mem y.pc = some (amount b) := by
    apply fetch_same_cells (s := s) (t := y) pc h.fetched
    intro j
    apply Eq.symm
    apply cells
    have owned' := owned
    rw [h.event] at owned'
    exact owned'.1 _ (.inl ⟨j.val,j.isLt,rfl⟩)
  have input : Literal b y := by
    intro no
    subst b
    have span : CellsOnRange s.mem y.mem (s.pc + 18200#64) 8 := by
      intro j hj
      apply cells
      rw [h.event] at owned
      exact owned.1 _ (.inr ⟨⟨false,s.pc + 18200#64,8⟩,List.mem_cons_self,rfl,j,hj,rfl⟩)
    rw [pc,← canRead_cells_eq _ _ _ _ span,← entry_read64_cells _ _ _ span]
    exact h.literal rfl
  have lit : AmountStep b ctx.profile ctx.base y r (sized b y) := by
    refine ⟨(congrArg State.status proj).symm.trans h.live,by rw [pc];exact h.linked,
      instr,input,(amount_effect b y input).symm,?_,?_⟩
    · rw [h.event,eq]
      simp only [sized,Arm64.State.setPC,Arm64.State.writeReg64,pc,sp]
    · rw [h.event]
      cases b <;> simp [access,DataAccess.Allowed]
      rw [← pc]
      exact (input rfl).1
  refine ⟨sized b y,.call (accept env (.load (b := b) lit ?_)),?_,?_⟩
  · change (⟨sized b y,fp⟩ : Machine) = ⟨Arm64.execInstWithSvc Arm64.noSyscalls (amount b) y,fp⟩
    rw [amount_effect b y input]
  · rw [eq,sizedProjection,sizedProjection,proj]
  · rw [eq];exact cells

#print axioms amountAccess
#print axioms amountFlow
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
