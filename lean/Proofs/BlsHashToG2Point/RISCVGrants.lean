import Proofs.BlsHashToG2Point.RISCVRecover
import Proofs.BlsHashToG2Point.RISCVContinue
import Proofs.BlsXmd.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)

open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

structure Grants (sc : BorrowScope) (base : Addr) (s : CPU) : Prop where
  permissions : ScopedPermissions sc s.mem
  assigned : ∀ p perm, s.mem.perm p = some perm →
    sc.protected p ∧ (perm.w = true → sc.exclusive p)
  executable : s.mem.canExec base (Crypto.Keccak256.byteLength riscvInstructions + 2) = true

theorem Grants.keep (g : Grants sc base s) (same : t.mem.perm = s.mem.perm) :
    Grants sc base t := by
  refine ⟨g.permissions.preserved (congrFun same),?_,?_⟩
  · rw [same]
    exact g.assigned
  · rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun same)]
    exact g.executable

theorem Grants.identity (g : Grants sc base s) : view sc s = s := by
  classical
  have mem : restrictMem sc s.mem = s.mem := by
    ext p
    cases h : s.mem.cells p with
    | none => simp [restrictMem,h]
    | some item =>
      obtain ⟨perm,byte⟩ := item
      cases perm with
      | none => simp [restrictMem,h,restrictPerm]
      | some flags =>
        have at_p : s.mem.perm p = some flags.rwx := by simp [Arm64.Memory.perm,h]
        obtain ⟨held,own⟩ := g.assigned _ _ at_p
        have mask : (flags.w && decide (sc.exclusive p)) = flags.w := by
          cases eq : flags.w
          · rfl
          · simp [own eq]
        simp [restrictMem,h,restrictPerm,held,mask]
  rw [view,mem]
  rfl

#print axioms Grants.keep
#print axioms Grants.identity

end Crypto.BlsHashToG2Point.RISCV64.Stages
