import Proofs.KzgVerifyCellKzgProofBatch.RISCVRebaseStep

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

theorem native {es : List (List Access)}
    (later : Tail env actual tick) (sync : SameStep env actual tick i m s k x)
    (run : NativeRun env i m s es n t) :
    ∃ f y, NativeRun actual (tick + i) k x es f y ∧
      SameStep env actual tick (i + es.length) n t f y ∧ (es = [] → s = t) := by
  induction run generalizing k x with
  | nil => exact ⟨_,_,.nil ..,sync,fun _ => rfl⟩
  | segment check path _ ih =>
    obtain ⟨_,_,first,mid,empty⟩ := ops later sync path
    obtain ⟨_,_,rest,done,nil⟩ := ih mid
    rw [← Nat.add_assoc] at rest
    refine ⟨_,_,.segment check first rest,?_,?_⟩
    · simpa only [List.length_append,Nat.add_assoc] using done
    · intro eq
      obtain ⟨l,r⟩ := List.append_eq_nil_iff.mp eq
      exact (empty l).trans (nil r)

theorem execute {es : List Event}
    (later : Tail env actual tick) (sync : SameStep env actual tick i m s k x)
    (run : Execution env i m s es n t) (different : s.pc ≠ t.pc) :
    Execution actual (tick + i) k x es n t := by
  cases run with
  | wrapper path =>
    obtain ⟨f,y,first,done,nil⟩ := wrapper later sync path
    obtain ⟨rfl,rfl⟩ := done.past (by
      have ne : es ≠ [] := fun h => different (congrArg CPU.pc (nil h))
      have := List.length_pos_of_ne_nil ne
      omega)
    exact .wrapper first
  | called first middle finish =>
    obtain ⟨_,_,left,pre,empty⟩ := wrapper later sync first
    obtain ⟨_,_,mid,post,no⟩ := native later pre middle
    obtain ⟨_,_,right,done,nil⟩ := wrapper later post finish
    obtain ⟨rfl,rfl⟩ := done.past (by
      by_contra bad
      apply different
      apply congrArg CPU.pc
      exact (empty (List.length_eq_zero_iff.mp (by omega))).trans
        ((no (List.length_eq_zero_iff.mp (by omega))).trans (nil (List.length_eq_zero_iff.mp (by omega)))))
    simp only [← Nat.add_assoc] at mid right
    exact .called left mid right

#print axioms native
#print axioms execute
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
