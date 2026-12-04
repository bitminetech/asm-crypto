import Proofs.AES128GHASH.RISCV64.CallReplay
import Proofs.RISCV64.SailScheduling

namespace AES128GHASH.RV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)
open Crypto.ARM64.Imported (allPerm_true_iff canExec_cells_eq read8_of_cell)
open LeanRV64D (instruction)

inductive ScheduledSail {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List GhashOp → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : ScheduledSail env tick m s [] [] m s
  | step {tick : Nat} {m next final : Machine} {s out : CPU} {op : GhashOp}
      {ops : List GhashOp} {events : List (List Access)} {ast : instruction}
      (projection : projectGhash (op.width, ast) = some op)
      (retired : stepScalar.run (resumeRAM m (env.advance tick s)) = .ok (some ast) next)
      (later : ScheduledSail env (tick + 1) next (op.step (s.write (env.advance tick s))) ops events final out) :
      ScheduledSail env tick m s (op :: ops)
        (op.accesses (s.write (env.advance tick s)) :: events) final out

private theorem place_after {base : Addr} {s : CPU} (place : ChunkCodePlacement imageBytes base s.mem)
    (op : GhashOp) : ChunkCodePlacement imageBytes base (op.step s).mem := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s)
    (·.x) base (byteLength imageBytes + 2)
  exact ⟨place.window, by simpa only [Arm64.Memory.canExec, same] using place.executable, place.packed⟩

set_option maxRecDepth 8192 in
theorem Replay.scheduled_sail {base : Addr} {s out : CPU} {scope : BorrowScope}
    {ops : List GhashOp} {events : List (List Access)}
    (run : Replay base s ops events out) (env : MemorySchedule scope.protected)
    (authority : ScopedPermissions scope s.mem)
    (loadedImage : loaded base s) (grants : CodeGrants imageBytes base s)
    (placement : ChunkCodePlacement imageBytes base s.mem)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (tick : Nat) (other : CPU) (agreement : BorrowAgreement scope.protected s other)
    {m : Machine} (board : ScalarBoard m) (model : StateAgrees m other) :
    ∃ final target, ScheduledSail env tick m other ops events final target ∧
      StateAgrees final target ∧ SystemRegistersAgree m final ∧
      BorrowAgreement scope.protected out target := by
  induction run generalizing tick other m with
  | nil => exact ⟨m, other, .nil tick m other, model, fun _ _ => rfl, agreement⟩
  | @step s out op ops events fetched allowed later ih =>
    let current := other.write (env.advance tick other)
    let resumed := resumeRAM m current.mem
    have overlay : BorrowAgreement scope.protected other current := ⟨rfl, rfl, env.preserves tick other⟩
    have before := agreement.trans overlay
    have mview : StateAgrees resumed current := resumeRAM_registers m other _ model.regs
    have mboard : ScalarBoard resumed := board.replaceRAM _
    have imageHeld (j : Nat) (within : j < byteLength imageBytes + 2) :
        scope.protected (base + BitVec.ofNat 64 j) :=
      authority.exec _ ((allPerm_true_iff s.mem (·.x) _ _).mp placement.executable j within)
    have imageCurrent : loaded base current := by
      intro j within
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (before.memory _ (imageHeld j (by omega))).symm)).trans
        (loadedImage j within)
    have execCurrent : current.mem.canExec base (byteLength imageBytes + 2) = true :=
      (canExec_cells_eq s.mem current.mem base _ (fun j within => before.memory _ (imageHeld j within))).symm.trans
        placement.executable
    have currentPlace : ChunkCodePlacement imageBytes base current.mem :=
      ⟨placement.window, execCurrent, placement.packed⟩
    have sameTrace := op.accesses_agree before
    have makesBorrow (a : Access) (seen : a ∈ op.accesses s) : CallAccess scope (memoryEvent a) :=
      permitted_access_borrow authority a (List.all_eq_true.mp allowed a seen)
    have inside (a : Access) (seen : a ∈ op.accesses s) : a.Within scope.protected :=
      Crypto.HMACSHA256.RISCV64.within_scope (makesBorrow a seen)
    have here : fetch base current = some op :=
      (fetch_agrees before (fun j within => imageHeld j (by omega))).symm.trans fetched
    have hereAllowed : (op.accesses current).all (Access.permitted current.mem) = true := by
      rw [← sameTrace]
      apply List.all_eq_true.mpr
      intro a member
      rw [← a.permitted_agrees s.mem current.mem _ before.memory (inside a member)]
      exact List.all_eq_true.mp allowed a member
    obtain ⟨off, pc, ⟨site⟩⟩ := fetch_site imageCurrent here
    have operands : OperandMemory current (op.accesses current) :=
      ⟨hereAllowed, fun a member data =>
        operand_window (makesBorrow a (by rwa [sameTrace])) ram data⟩
    have executable := List.all_eq_true.mp hereAllowed _ (op.fetch_member current)
    obtain ⟨ast, next, visible, retires, nextModel, nextSystem⟩ :=
      native_site mboard mview imageCurrent currentPlace pc site
        (linked_site_decode site resumed mboard.decode) (linked_site_ordinary site) executable operands
    have advance := op.step_agrees before inside
    obtain ⟨final, target, rest, finalModel, preserved, finalAgree⟩ :=
      ih (authority.preserved (op.permissions s)) (code_loaded_after loadedImage grants allowed)
        (code_grants_after grants op) (place_after placement op)
        (tick + 1) (op.step current) advance (mboard.of_system nextSystem) nextModel
    have scheduled : ScheduledSail env tick m other (op :: ops) (op.accesses current :: events) final target :=
      .step visible retires rest
    have mSystem : SystemRegistersAgree m resumed := fun _ _ => rfl
    exact ⟨final, target, by rwa [sameTrace], finalModel, mSystem.trans (nextSystem.trans preserved), finalAgree⟩

#print axioms Replay.scheduled_sail
end AES128GHASH.RV64
