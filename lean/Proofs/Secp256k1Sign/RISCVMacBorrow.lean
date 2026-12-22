import Proofs.Secp256k1Sign.RISCVMacCore
import Proofs.HMACSHA256.RISCV64Scheduling

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.HMACSHA256.RISCV64
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem MacCore.schedule {base j s c events o scope} (h : MacCore base j s c events o)
    (permissions : ScopedPermissions scope (macEntry j s).mem)
    (env : MemorySchedule scope.protected) (tick : Nat) {actual : CPU}
    (agree : BorrowAgreement scope.protected (macEntry j s) actual) :
    ∃ out, ScheduledExecution (base + destination .mac) env tick actual events out ∧
      BorrowAgreement scope.protected o out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  have owned := h.serial.borrowed_accesses scope permissions
  obtain ⟨out,run,after⟩ := h.serial.scheduled env tick agree
    (fun e he a ha => within_scope (owned e he a ha))
    (fun i hi => permissions.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mp
      h.child.shaCode.executable i hi))
  exact ⟨out,run,after,owned⟩

end Crypto.Secp256k1.Sign.RISCV64
