import Proofs.BlsG2Neg.RISCV64Path
import Proofs.RISCV64.Generated.SailBlsG2NegDecode
import Proofs.BlsG1Neg.RISCV64Sail

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution decodeChunk)
open Crypto.P256.ModAdd.RISCV64.Linked (Scheduled SailRun)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Keccak256 (byteLength)
open LeanRV64D

abbrev EndState := CPU × Machine
abbrev PolySail {scope : BorrowScope} (env : MemorySchedule scope.protected) :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env

/-- The three parts share the same actual Sail machines at both call boundaries. -/
def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : EndState) : Prop :=
  SystemRegistersAgree env.machine out.2 ∧ StateAgrees out.2 out.1 ∧
  ∃ m₁ m₂ s₁ s₂ early middle late,
    PolySail env.schedule 0 env.machine c.cpu early m₁ s₁ ∧
    SailRun env.schedule early.length m₁ s₁ middle m₂ s₂ ∧
    PolySail env.schedule (early.length + middle.length) m₂ s₂ late out.2 out.1 ∧
    events = early ++ middle ++ late

private theorem poly_permission {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (path : Replay bytes base s ops events t)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) : ScopedPermissions scope t.mem := by
  induction path with
  | nil => exact permissions
  | step _ _ _ ih => exact ih (permissions.preserved (Op.permissions _ _))

private theorem aes_permission {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {events : List (List Access)} (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) : ScopedPermissions scope t.mem := by
  induction path with
  | nil => exact permissions
  | step _ _ _ ih => exact ih (permissions.preserved (Crypto.AES128CTR.RISCV64.Op.permissions _ _))

private theorem callee_permission {s t start : CPU} {events : List (List Access)}
    (path : Crypto.BlsFp2Neg.RISCV64.Path start s events t)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) : ScopedPermissions scope t.mem := by
  induction path with
  | nil => exact permissions
  | segment _ front _ ih => exact ih (aes_permission front permissions)

theorem Executed.allowed {base : Addr} {c : Invocation base} {early mid late : List (List Access)}
    (run : Executed c early mid late) :
    ∀ e ∈ early ++ mid ++ late, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  intro e seen a member
  rcases List.mem_append.mp seen with earlyOrMid | later
  · rcases List.mem_append.mp earlyOrMid with pre | field
    · exact run.setup.borrowed_accesses c.permissions e pre a member
    · exact run.child.borrowed_accesses (poly_permission run.setup c.permissions) e field a member
  · exact run.suffix.borrowed_accesses (callee_permission run.child (poly_permission run.setup c.permissions)) e later a member

private theorem wrapper_valid : (riscvInstructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

private theorem wrapper_certificate (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions m i := by
  apply blsG2NegDecode m profile
  rw [show blsG2NegStarts = List.range riscvInstructions.length by decide +kernel]
  exact List.mem_range.mpr inside

private theorem child_held {base : Addr} {c : Invocation base} (r : Ready c) :
    Crypto.BlsFp2Neg.RISCV64.HoldsImage (called c.cpu) (scope base c.cpu) := by
  constructor
  intro image i inside
  cases image with
  | caller =>
    change (scope base c.cpu).protected ((called c.cpu).pc + BitVec.ofNat 64 i)
    rw [r.pc]
    exact c.image_held .callee i inside
  | fpNeg =>
    change (scope base c.cpu).protected
      ((called c.cpu).pc + BitVec.ofInt 64 Crypto.BlsFp2Neg.riscvReferenceDelta + BitVec.ofNat 64 i)
    rw [r.pc]
    exact c.image_held .coefficient i inside

private theorem child_place {base : Addr} {c : Invocation base} (r : Ready c) (env : c.Environment) :
    Crypto.BlsFp2Neg.RISCV64.SailPlacement (called c.cpu) (scope base c.cpu) := by
  refine ⟨child_held r, ?_, env.ram⟩
  intro image
  cases image with
  | caller =>
    change RAMWindow (called c.cpu).pc (byteLength Crypto.BlsFp2Neg.riscvInstructions + 2)
    rw [r.pc]
    exact (env.placement .callee).window
  | fpNeg =>
    change RAMWindow ((called c.cpu).pc + BitVec.ofInt 64 Crypto.BlsFp2Neg.riscvReferenceDelta)
      (byteLength Crypto.BlsFpNeg.riscvInstructions + 2)
    rw [r.pc]
    exact (env.placement .coefficient).window

private theorem keep_segment {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {bytes keepBytes : List (Array UInt8)} {base keepBase : Addr} {s out : CPU} {events : List (List Access)}
    (segment : Scheduled bytes base env tick s events out) (image : ScheduledCode env keepBytes keepBase s) :
    ScheduledCode env keepBytes keepBase out := by
  induction segment with
  | nil => exact image
  | @step tick s out op events fetched grants later ih =>
    let live := s.write (env.advance tick s)
    have first : ScheduledCodeFrame env tick s (op.step live) := by
      apply ScheduledCodeFrame.step (Crypto.AES128CTR.RISCV64.Op.permissions op live) _ (.nil _ _)
      intro p hx
      have executable : (live.mem.perm p).x = true := hx
      exact op.protected_cell live p grants (by simp [executable])
    exact ih (first.keep image)

private theorem keep_child {base : Addr} {c : Invocation base} {env : c.Environment}
    {time : Nat} {s out : CPU} {events : List (List Access)}
    (child : Crypto.BlsFp2Neg.RISCV64.ScheduledPath (called c.cpu) env.schedule time s events out)
    (image : ScheduledCode env.schedule riscvInstructions base s) :
    ScheduledCode env.schedule riscvInstructions base out := by
  induction child with
  | nil => exact image
  | segment _ _ front _ ih => exact ih (keep_segment front image)

set_option maxRecDepth 8192 in
theorem Executed.scheduled {base : Addr} {c : Invocation base} {early mid late : List (List Access)}
    (run : Executed c early mid late) (r : Ready c) (env : c.Environment) :
    ∃ out, SailExecution c env (early ++ mid ++ late) out ∧
      BorrowAgreement (scope base c.cpu).protected (complete c.cpu) out.1 := by
  have pre (e) (he : e ∈ early) := run.allowed e (List.mem_append_left _ (List.mem_append_left _ he))
  have field (e) (he : e ∈ mid) := run.allowed e (List.mem_append_left _ (List.mem_append_right _ he))
  have last (e) (he : e ∈ late) := run.allowed e (List.mem_append_right _ he)
  have held (i : Nat) (hi : i < byteLength riscvInstructions) :
      (scope base c.cpu).protected (base + BitVec.ofNat 64 i) := c.image_held .wrapper i (by
        change i < byteLength riscvInstructions + 2
        omega)
  obtain ⟨s₁, first, firstView⟩ := run.setup.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (pre e he a ha)) held
  obtain ⟨s₂, middle, middleView⟩ := run.child.scheduled env.schedule early.length
    run.childPlaced (child_held r) firstView field
  obtain ⟨s₃, final, finalView⟩ := run.suffix.scheduled env.schedule (early.length + mid.length)
    middleView (fun e he a ha => within_scope (last e he a ha)) held
  have code : ScheduledCode env.schedule riscvInstructions base c.cpu :=
    ⟨c.nativeImage .wrapper, env.placement .wrapper, held, env.executable .wrapper⟩
  have firstPlaced := first.placement code.image code.place code.held code.executable
    (fun e he a ha kind => data_window_of_scope (pre e he a ha) env.ram kind)
  obtain ⟨m₁, sailFirst, viewFirst, savedFirst⟩ :=
    first.to_sail firstPlaced wrapper_valid wrapper_certificate env.board env.entry
  obtain ⟨m₂, sailMiddle, viewMiddle, savedMiddle⟩ :=
    middle.to_sail (child_place r env) field (env.board.of_system savedFirst) viewFirst
  have leadingCode := (Crypto.BlsG1Neg.RISCV64.code_frame first).keep code
  have finalCode := keep_child middle leadingCode
  have finalPlaced := final.placement finalCode.image finalCode.place finalCode.held finalCode.executable
    (fun e he a ha kind => data_window_of_scope (last e he a ha) env.ram kind)
  have kept := savedFirst.trans savedMiddle
  obtain ⟨m₃, sailFinal, viewFinal, savedFinal⟩ :=
    final.to_sail finalPlaced wrapper_valid wrapper_certificate (env.board.of_system kept) viewMiddle
  exact ⟨(s₃, m₃), ⟨kept.trans savedFinal, viewFinal,
    ⟨m₁, m₂, s₁, s₂, early, mid, late, sailFirst, sailMiddle, sailFinal, rfl⟩⟩, finalView⟩

end Crypto.BlsG2Neg.RISCV64
