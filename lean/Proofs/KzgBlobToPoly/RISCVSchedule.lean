import Proofs.KzgBlobToPoly.RISCVLinked
import Proofs.KzgFrFromBytes.RISCVSail

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op decodeChunk ScheduledExecution)

private theorem image_supported (i : Image) : (i.bytes.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  cases i
  · exact wrapper_valid
  · rename_i child
    cases child
    · exact Crypto.Kzg.FrFromBytes.RISCV64.wrapper_valid
    · exact Crypto.Kzg.FrMul.RISCV64.operand_forms

private theorem image_certificate (i : Image) (m : Machine) (offset : Nat)
    (profile : DecodeProfile m) (inside : offset < i.bytes.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk i.bytes m offset := by
  cases i
  · exact sail_certificate m offset profile inside
  · rename_i child
    cases child
    · exact Crypto.Kzg.FrFromBytes.RISCV64.sail_certificate m offset profile inside
    · exact Crypto.Kzg.FrMul.RISCV64.sail_certificate m offset profile inside

private theorem code_frame {bytes : List (Array UInt8)} {base : Addr} {P : Addr → Prop}
    {env : MemorySchedule P} {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)}
    (run : ScheduledExecution bytes base env tick s ops events out) :
    ScheduledCodeFrame env tick s out := by
  induction run with
  | nil => exact .nil _ _
  | step _ grants _ ih =>
    refine .step (Op.permissions _ _) ?_ ih
    intro p executable
    exact Op.protected_cell _ _ p grants (by simp [executable])

abbrev NativeExecution {P : Addr → Prop} (env : MemorySchedule P) (tick : Nat)
    (m : Machine) (s : CPU) (events : List (List Access)) (last : Machine) (out : CPU) :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events last out

theorem Path.scheduled {base : Addr} {start finish : CPU} {events : List (List Access)}
    (path : Path base start events finish) {borrows : BorrowScope}
    (permissions : ScopedPermissions borrows start.mem) (env : MemorySchedule borrows.protected)
    (ram : ∀ p, borrows.protected p → RAMWindow p 1)
    (tick : Nat) (initial : Machine) (board : ScalarBoard initial)
    (actual : CPU) (agrees : StateAgrees initial actual)
    (rel : BorrowAgreement borrows.protected start actual)
    (code : ∀ i : Image, ScheduledCode env i.bytes (i.address base) actual) :
    ∃ last out, NativeExecution env tick initial actual events last out ∧
      StateAgrees last out ∧ SystemRegistersAgree initial last ∧ BorrowAgreement borrows.protected finish out := by
  induction path generalizing tick initial actual with
  | nil => exact ⟨initial, actual, .nil tick initial actual, agrees, fun _ _ => rfl, rel⟩
  | @cons s t out ops head tail i block rest ih =>
    have allowed := block.borrowed_accesses permissions
    obtain ⟨middle, first, middleRel⟩ := block.scheduled env tick rel
      (fun e seen a here => within_scope (allowed e seen a here)) (code i).held
    have site := code i
    have placement := first.placement site.image site.place site.held site.executable
      (fun e seen a here kind => data_window_of_scope (allowed e seen a here) ram kind)
    obtain ⟨next, native, newAgrees, system⟩ := first.to_sail placement (image_supported i) (image_certificate i) board agrees
    have newCode (tag : Image) := (code_frame first).keep (code tag)
    obtain ⟨last, final, finalRun, finalAgrees, tailSystem, finishRel⟩ :=
      ih (Replay.preserved_permissions block permissions) (tick + head.length) next (board.of_system system)
        middle newAgrees middleRel newCode
    exact ⟨last, final, native.append finalRun, finalAgrees, system.trans tailSystem, finishRel⟩

theorem realize_path {base : Addr} (c : Invocation base) (env : c.Environment)
    {out : CPU} {trace : List (List Access)} (path : Path base c.cpu trace out) :
    ∃ last actual, NativeExecution env.schedule 0 env.machine c.cpu trace last actual ∧ StateAgrees last actual ∧
      SystemRegistersAgree env.machine last ∧ BorrowAgreement (scope base c.cpu c.n).protected out actual ∧
      ∀ step ∈ trace, ∀ access ∈ step, CallAccess (scope base c.cpu c.n) (memoryEvent access) := by
  have code (tag : Image) : ScheduledCode env.schedule tag.bytes (tag.address base) c.cpu :=
    ⟨c.images tag, env.placement tag, c.code_held tag, env.executable tag⟩
  obtain ⟨last, actual, run, agrees, system, same⟩ := path.scheduled c.permissions env.schedule env.ram
    0 env.machine env.board c.cpu env.initial (BorrowAgreement.refl _ _) code
  exact ⟨last, actual, run, agrees, system, same, path.allowed c.permissions⟩

end Crypto.Kzg.BlobToPoly.RISCV64
