import Proofs.KzgBlobToPoly.RISCVLinked
import Proofs.BlsFp6Mul.RISCVPolyViewReplay
import Proofs.KzgFrFromBytes.RISCVSail

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op decodeChunk ScheduledExecution)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read8 restricted_read64 restricted_read
  restricted_write restricted_exec restricted_scope poly_restore_replay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

private theorem byte_read {scope : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : scope.protected p) (read : m.canRead p 1 = true) :
    (restrictMem scope m).canRead p 1 = true :=
  (restricted_read (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using held)).trans read

private theorem byte_write {scope : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : scope.exclusive p) (write : m.canWrite p 1 = true) :
    (restrictMem scope m).canWrite p 1 = true :=
  (restricted_write (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using held)).trans write

noncomputable def borrowedCPU {base : Addr} (c : Invocation base) : CPU :=
  view (scope base c.cpu c.n) c.cpu

set_option maxRecDepth 32000 in
noncomputable def Invocation.borrowed {base : Addr} (c : Invocation base) : Invocation base :=
  { c with
    cpu := borrowedCPU c
    count := (restricted_read64 _ _ _).trans c.count
    images := by
      intro i
      have readback : (fun p => UInt8.ofBitVec ((borrowedCPU c).mem.read8 p)) =
          (fun p => UInt8.ofBitVec (c.cpu.mem.read8 p)) := by
        funext p
        exact congrArg UInt8.ofBitVec (restricted_read8 _ _ _)
      unfold Crypto.Poly1305.RISCV64.loaded
      rw [readback]
      exact c.images i
    executable := fun i => (restricted_exec (scope := scope base c.cpu c.n) (fun j inside =>
      .inl (.inl ⟨i, caller_region_contains_offset _ (c.imageValid i) j inside⟩))).trans (c.executable i)
    countRead := fun p h => byte_read (.inl (.inr (.inr (.inr (.inr h))))) (c.countRead p h)
    stackRead := fun p h => byte_read (.inr (.inl h)) (c.stackRead p h)
    stackWrite := fun p h => byte_write (.inl h) (c.stackWrite p h)
    outputWrite := fun p h => byte_write (.inr h) (c.outputWrite p h)
    inputRead := fun p h => byte_read (.inl (.inr (.inr (.inr (.inl h))))) (c.inputRead p h)
    poolRead := fun p h => byte_read (.inl (.inr (.inl h))) (c.poolRead p h)
    radixRead := fun p h => byte_read (.inl (.inr (.inr (.inl h)))) (c.radixRead p h)
    radix := by simpa only [borrowedCPU, view, CPU.write, readLimbs, restricted_read64] using c.radix
    constants := by simpa only [borrowedCPU, view, CPU.write, readLimbs, restricted_read64] using c.constants
    inverse := (restricted_read64 _ _ _).trans c.inverse }

theorem Path.restore {base : Addr} {scope : BorrowScope} {start finish : CPU}
    {events : List (List Access)} (path : Path base start events finish)
    (cpu : CPU) (narrowed : start = view scope cpu) :
    ∃ out, Path base cpu events out ∧ finish = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = cpu.mem.cells p := by
  induction path generalizing cpu with
  | nil => exact ⟨cpu, .nil _, narrowed, fun _ _ => rfl⟩
  | cons tag block _ ih =>
    obtain ⟨mid, first, narrow, outside⟩ := poly_restore_replay block cpu narrowed
    obtain ⟨out, rest, same, frame⟩ := ih mid narrow
    exact ⟨out, .cons tag first rest, same, fun p h => (frame p h).trans (outside p h)⟩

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
    (permissions : ∀ e ∈ events, ∀ a ∈ e, CallAccess borrows (memoryEvent a))
    (env : MemorySchedule borrows.protected)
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
    have allowed e (hit : e ∈ head) a member := permissions e
      (List.mem_append_left _ hit) a member
    obtain ⟨middle, first, middleRel⟩ := block.scheduled env tick rel
      (fun e seen a here => within_scope (allowed e seen a here)) (code i).held
    have site := code i
    have placement := first.placement site.image site.place site.held site.executable
      (fun e seen a here kind => data_window_of_scope (allowed e seen a here) ram kind)
    obtain ⟨next, native, newAgrees, system⟩ := first.to_sail placement (image_supported i) (image_certificate i) board agrees
    have newCode (tag : Image) := (code_frame first).keep (code tag)
    obtain ⟨last, final, finalRun, finalAgrees, tailSystem, finishRel⟩ :=
      ih (fun e hit a member => permissions e (List.mem_append_right _ hit) a member) (tick + head.length) next (board.of_system system)
        middle newAgrees middleRel newCode
    exact ⟨last, final, native.append finalRun, finalAgrees, system.trans tailSystem, finishRel⟩

theorem realize_path {base : Addr} (c : Invocation base) (env : c.Environment)
    {out : CPU} {trace : List (List Access)} (path : Path base c.borrowed.cpu trace out) :
    ∃ physical last actual,
      NativeExecution env.schedule 0 env.machine c.cpu trace last actual ∧ StateAgrees last actual ∧
      SystemRegistersAgree env.machine last ∧ BorrowAgreement (scope base c.cpu c.n).protected physical actual ∧
      out = view (scope base c.cpu c.n) physical ∧
      (∀ p, ¬(scope base c.cpu c.n).exclusive p → physical.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ step ∈ trace, ∀ access ∈ step, CallAccess (scope base c.cpu c.n) (memoryEvent access) := by
  have allowed := path.allowed (restricted_scope (scope base c.cpu c.n) c.cpu.mem)
  obtain ⟨physical, real, narrowed, frame⟩ := path.restore c.cpu rfl
  have code (tag : Image) : ScheduledCode env.schedule tag.bytes (tag.address base) c.cpu :=
    ⟨c.images tag, env.placement tag, c.code_held tag, env.executable tag⟩
  obtain ⟨last, actual, run, agrees, system, same⟩ := real.scheduled allowed env.schedule env.ram
    0 env.machine env.board c.cpu env.initial (BorrowAgreement.refl _ _) code
  exact ⟨physical, last, actual, run, agrees, system, same, narrowed, frame, allowed⟩

end Crypto.Kzg.BlobToPoly.RISCV64
