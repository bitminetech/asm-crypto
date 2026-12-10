import Proofs.BlsG1InSubgroup.RISCVCodeFrame
import Proofs.BlsG1InSubgroup.RISCVSavedFrame
import Proofs.BlsG1InSubgroup.RISCVWrapperRetirement

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlots frameSlot frameSlot_index)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun checkFragment)

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000

theorem capture_checked : checkFragment riscvInstructions 0 (wrapperSpan 0 16) = true := by
  decide +kernel

theorem capture_slot_grants (s : CPU)
    (write : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (fullStack s) s.mem) :
    ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 336 + savedOffset 336 slot) .double).permitted s.mem = true := by
  intro slot member
  have indices : frameSlots = (List.range 13).map frameSlot := by decide +kernel
  rw [indices] at member
  obtain ⟨i, inRange, rfl⟩ := List.mem_map.mp member
  have inside := List.mem_range.mp inRange
  have index : (frameSlot i).index = i := frameSlot_index ⟨i, inside⟩
  have addr : reservedStack s 336 + savedOffset 336 (frameSlot i) =
      (fullStack s).base + BitVec.ofNat 64 (2384 + 8 * i) := by
    unfold reservedStack savedOffset fullStack
    rw [index]
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul]
    bv_omega
  rw [addr]
  exact write (2384 + 8 * i) (by omega) (by change 2384 + 8 * i + 8 ≤ 2496; omega)

theorem retire_capture {base : Addr} {s : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {machine : Machine}
    (pc : s.pc = base) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (write : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (fullStack s) s.mem)
    (permission : ScopedPermissions (scopeAt base s) s.mem)
    (ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine s) :
    ∃ final out, SailRun env tick machine s (observations (wrapperSpan 0 16) s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base s).protected (runDecoded (wrapperSpan 0 16) s) out ∧
      (∀ e ∈ observations (wrapperSpan 0 16) s, ∀ a ∈ e, CallAccess (scopeAt base s) (memoryEvent a)) := by
  have runnable : s.mem.canExec base (Crypto.Keccak256.byteLength riscvInstructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp entry.place.executable j (by omega)
  exact retire_fragment capture_checked (by simpa using pc) entry.image ⟨align, runnable⟩
    (capture_grants s (capture_slot_grants s write)) ⟨rfl,rfl,fun _ _ => rfl⟩ permission entry ram board view

#print axioms capture_slot_grants
#print axioms retire_capture

end Crypto.BlsG1InSubgroup.RISCV64
