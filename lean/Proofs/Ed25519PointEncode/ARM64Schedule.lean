import Proofs.Ed25519PointEncode.ARM64PowerFrame
import Proofs.Poly1305.ARM64LinkedPermissions

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Operation LinkedSchedule)
open Crypto.Poly1305.ARM64 (local_permissions local_keeps_read)

theorem schedulePreservesAccess {Image : Type} {imageAt : Image → Arm64.Program}
    {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick : Nat} {s out : State} {seen : List InstructionObservation}
    (run : LinkedSchedule imageAt env tick s seen out) (p : Word) (owned : scope.protected p) :
    (s.mem.canRead p 1 = true → out.mem.canRead p 1 = true) ∧
      out.mem.canWrite p 1 = s.mem.canWrite p 1 := by
  induction run with
  | nil => exact ⟨id, rfl⟩
  | @step t before after op routine events form _ _ _ _ _ _ ih =>
    let advanced := env.advance t before
    have cells : CellsOnRange advanced.mem before.mem p 1 := by
      intro j small
      have zero : j = 0 := by omega
      subst j
      simpa only [BitVec.add_zero] using (env.cells t before trivial p owned).symm
    have read := canRead_cells_eq _ _ _ _ cells
    have write := canWrite_cells_eq _ _ _ _ cells
    have localRead (granted : advanced.mem.canRead p 1 = true) :
        (Crypto.ChaCha20.ARM64.execute op advanced).mem.canRead p 1 = true := by
      cases form with
      | localStep allowed => exact local_keeps_read _ allowed _ _ _ granted
      | call => exact granted
      | pure effect => simpa only [effect.keepsMemory] using granted
    have localWrite :
        (Crypto.ChaCha20.ARM64.execute op advanced).mem.canWrite p 1 = advanced.mem.canWrite p 1 := by
      cases form with
      | localStep allowed =>
        unfold Arm64.Memory.canWrite
        simp only [Arm64.Memory.allPerm]
        have permissions : (Crypto.ChaCha20.ARM64.execute op advanced).mem.perm p = advanced.mem.perm p :=
          local_permissions _ allowed advanced p
        rw [permissions]
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
    exact ⟨fun granted => ih.1 (localRead (read.trans granted)), ih.2.trans (localWrite.trans write)⟩

end Crypto.Ed25519.PointEncode.ARM64
