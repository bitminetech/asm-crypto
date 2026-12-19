import Proofs.BlsCoreVerify.RISCVKeySite
import Proofs.BlsCoreVerify.RISCVAmbient

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

namespace Crypto.BlsCoreVerify.RISCV64.Stages
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine OpSchedule)
open Crypto.BlsKeyValidatePoint.RISCV64 (Projection NativeRun)
open Crypto.BlsG2Decode.RISCV64 (Tracked)
open Crypto.BlsClearCofactor.RISCV64 (Trace)
open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq)

variable {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {m n : Machine}
  {s t : CPU} {e : Trace}

theorem key_tracked (h : NativeRun env tick m s e n t) : Tracked env tick m s e n t := by
  induction h with
  | nil => exact .nil ..
  | segment checked path _ ih =>
    cases checked with
    | aes => exact .append (.ops .aes path) ih
    | poly => exact .append (.ops .poly path) ih
    | scalar => exact .append (.ops .scalar path) ih
    | exponent => exact .append (.ops .exponent path) ih

theorem key_op_perm {α : Type} {project : _ → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    (checked : Projection α project width apply observe) (op : α) (s : CPU) (p : Addr) :
    (apply op s).mem.perm p = s.mem.perm p := by
  cases checked with
  | aes => exact op.permissions s p
  | poly => exact op.permissions s p
  | scalar =>
    cases op with
    | core i => exact i.permissions s p
    | shiftRight => rfl
  | exponent =>
    cases op with
    | core i => exact i.permissions s p
    | shiftNibble => rfl
    | branchSigned branch off =>
      simp only [Crypto.BlsFpPow.RISCV64.Op.step]
      split <;> rfl

theorem key_segment_perm {α : Type} {project : _ → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    (checked : Projection α project width apply observe)
    (run : OpSchedule project width apply observe env tick m s e n t) (p : Addr) (held : P p) :
    t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @cons tick m next final s out op ast events decoded projection step tail ih =>
    refine ih.trans ((key_op_perm checked op (s.write (env.advance tick s)) p).trans ?_)
    change (env.advance tick s).perm p = s.mem.perm p
    rw [Arm64.Memory.perm,Arm64.Memory.perm,env.preserves tick s p held]

theorem key_perm (h : NativeRun env tick m s e n t) (p : Addr) (held : P p) :
    t.mem.perm p = s.mem.perm p := by
  induction h with
  | nil => rfl
  | segment checked path _ ih => exact ih.trans (key_segment_perm checked path p held)

theorem key_reads {a b : Arm64.Memory}
    (each : ∀ p, a.canRead p 1 = true → b.canRead p 1 = true)
    (p : Addr) (k : Nat) (h : a.canRead p k = true) : b.canRead p k = true := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true] at h ⊢
    have f := each p
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_true,Bool.and_eq_true] at f
    have head := f ⟨h.1.1,h.2.1⟩
    have tail := ih (p+1#64) (by rw [Arm64.Memory.canRead,Bool.and_eq_true];exact ⟨h.1.2,h.2.2⟩)
    rw [Arm64.Memory.canRead,Bool.and_eq_true] at tail
    exact ⟨⟨head.1,tail.1⟩,⟨head.2,tail.2⟩⟩

#print axioms key_tracked
#print axioms key_op_perm
#print axioms key_segment_perm
#print axioms key_perm
#print axioms key_reads

end Crypto.BlsCoreVerify.RISCV64.Stages
