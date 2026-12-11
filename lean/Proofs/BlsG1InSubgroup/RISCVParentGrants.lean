import Proofs.BlsG1InSubgroup.RISCVMixedGrants
import Proofs.BlsG1InSubgroup.RISCVFieldContext
import Proofs.BlsG1InSubgroup.RISCVScalarResources

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_write_of_bytes)
open Crypto.BlsG1Add.Standard.RISCV64 (WriteWindow)

theorem FieldCallerMemory.write_window {base : Addr} {original s : CPU}
    (memory : FieldCallerMemory base original s) :
    WriteWindow (fullStack original) s.mem := by
  intro offset aligned fits
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_,caller_write_of_bytes _ _ _ (fun j hj => ?_)⟩
  · change ((original.reg 2#5 - 2496#64 + BitVec.ofNat 64 offset).toNat % 8) = 0
    have sp := memory.stackAligned
    bv_omega
  · rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact memory.stackWrite _ (caller_region_contains_offset _ memory.stackValid _ (by change j < 8 at hj; omega))

theorem FieldCallerMemory.scalar {base : Addr} {original s : CPU}
    (memory : FieldCallerMemory base original s) :
    ScalarStackContext original s := by
  have point : Crypto.BlsG1Double.pointRegion (s.reg 9#5) = originalPoint original := by
    rw [memory.originalPointPointer]
    rfl
  refine ⟨memory.stackPosition,memory.stackRead,memory.stackWrite,memory.write_window,
    memory.stackAligned,memory.stackValid,?_,?_,?_⟩
  · rw [point]
    exact ⟨memory.pointValid,memory.pointRead⟩
  · rw [point]
    exact fun a both => memory.pointApart a ⟨both.2,both.1⟩
  · rw [memory.originalPointPointer]
    exact memory.pointAligned

theorem MixedRun.write_byte {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n : Machine} {s t : CPU} {events : List (List Access)}
    (run : MixedRun env tick m s events n t) (a : Addr) (held : P a) :
    t.mem.canWrite a 1 = s.mem.canWrite a 1 := by
  simp only [Arm64.Memory.canWrite,Arm64.Memory.allPerm]
  rw [run.permissions a held]

theorem MixedRun.field_caller {base : Addr} {original s t : CPU} {tick : Nat} {m n : Machine}
    {env : MemorySchedule (scopeAt base original).protected} {events : List (List Access)}
    (run : MixedRun env tick m s events n t) (caller : FieldCallerMemory base original s)
    (stack : t.reg 2#5 = s.reg 2#5) (point : t.reg 9#5 = s.reg 9#5) :
    FieldCallerMemory base original t :=
  caller.transport stack point
    (fun a held old => run.read_byte a held old)
    (fun a held old => (run.write_byte a (.inr (.inl held))).trans old)

#print axioms MixedRun.field_caller

end Crypto.BlsG1InSubgroup.RISCV64
