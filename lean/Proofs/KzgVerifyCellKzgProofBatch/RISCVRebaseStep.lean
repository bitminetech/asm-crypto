import Proofs.KzgVerifyCellKzgProofBatch.RISCVRebase

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.KzgValidateG1.RISCV64 (WrapperRun ScheduledStep Execution Event)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient)
variable {P Q : Addr → Prop} {env : MemorySchedule P} {actual : MemorySchedule Q}
  {tick i : Nat} {m n f k : Machine} {s t u x y : CPU}

theorem instruction {op : Crypto.KzgValidateG1.RISCV64.Operation} {e : Event}
    (sync : SameStep env actual tick i m s k x) (step : ScheduledStep env op i m s e n t) :
    ScheduledStep actual op (tick + i) k x e n t := by
  obtain ⟨ast,project,retired⟩ := step.projected
  refine ⟨⟨ast,project,?_⟩,?_,?_,step.related,sync.system.trans step.system⟩
  · rw [← sync.ram]
    exact retired
  · rw [← sync.cpu]
    exact step.observes
  · rw [← sync.cpu]
    exact step.effect

theorem wrapper {es : List Event}
    (later : Tail env actual tick) (sync : SameStep env actual tick i m s k x)
    (run : WrapperRun env i m s es n t) :
    ∃ f y, WrapperRun actual (tick + i) k x es f y ∧
      SameStep env actual tick (i + es.length) n t f y ∧ (es = [] → s = t) := by
  induction run generalizing k x with
  | nil => exact ⟨_,_,.nil ..,sync,fun _ => rfl⟩
  | cons step _ ih =>
    obtain ⟨_,_,rest,done,_⟩ := ih (later.next _ _ _)
    rw [← Nat.add_assoc] at rest
    refine ⟨_,_,.cons (instruction sync step) rest,?_,by simp⟩
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using done

theorem ops {α : Type} {project : Nat × LeanRV64D.instruction → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access} {es : List (List Access)}
    (later : Tail env actual tick) (sync : SameStep env actual tick i m s k x)
    (run : OpSchedule project width apply observe env i m s es n t) :
    ∃ f y, OpSchedule project width apply observe actual (tick + i) k x es f y ∧
      SameStep env actual tick (i + es.length) n t f y ∧ (es = [] → s = t) := by
  induction run generalizing k x with
  | nil => exact ⟨_,_,.nil ..,sync,fun _ => rfl⟩
  | @cons j a b d p q op ast es decoded proj step _ ih =>
    obtain ⟨_,_,rest,done,_⟩ := ih (later.next _ _ _)
    rw [← Nat.add_assoc] at rest
    rw [sync.cpu] at rest ⊢
    refine ⟨_,_,.cons (ast := ast) ?_ proj ?_ rest,?_,by simp⟩
    · dsimp only [Crypto.RISCV64.CPU.write] at decoded ⊢
      have mem := congrArg CPU.mem sync.cpu
      have pc := congrArg CPU.pc sync.cpu
      dsimp only [CPU.write] at mem pc
      rw [← sync.ram,← mem,← pc]
      exact decoded
    · rw [← sync.ram]
      exact step
    · simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using done

#print axioms instruction
#print axioms wrapper
#print axioms ops
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
