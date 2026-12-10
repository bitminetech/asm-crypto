import Proofs.BlsG1Mul.RISCVStandardChildPlacement

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem image_grants_preserved (entry s t : CPU) {events}
    (run : Replay (imagesAt entry) s events t) (grants : ImageGrants entry s) :
    ImageGrants entry t := by
  refine ⟨?_, grants.even⟩
  intro r
  simpa only [Arm64.Memory.canExec, allPerm_eq_of_perm run.keeps_permissions] using grants.executable r

theorem workspace_rights_preserved (entry s t : CPU) {events}
    (run : Replay (imagesAt entry) s events t) (rights : WorkspaceRights s)
    (sameStack : t.reg 2#5 = s.reg 2#5) : WorkspaceRights t := by
  have regions : activeStack t = activeStack s := by
    simp only [activeStack, sameStack]
  refine ⟨?_, ?_, ?_⟩
  · rw [regions]; exact rights.valid
  · intro p hit
    rw [regions] at hit
    have held := run.keeps_access (Crypto.RISCV64.Access.read p .byte)
      (by simpa [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using rights.readable p hit)
    simpa [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using held
  · intro p hit
    rw [regions] at hit
    simpa only [Arm64.Memory.canWrite, allPerm_eq_of_perm run.keeps_permissions] using rights.writable p hit

#print axioms image_grants_preserved
#print axioms workspace_rights_preserved
end Crypto.BlsG1Mul.Standard.RISCV64
