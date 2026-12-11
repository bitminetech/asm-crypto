import Proofs.BlsG2Neg.RISCV64Path
import Proofs.RISCV64.Generated.SailBlsG2NegDecode
import Proofs.BlsG1Neg.RISCV64Sail
import Proofs.BlsFp6Mul.RISCVPolyViewReplay

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution decodeChunk)
open Crypto.P256.ModAdd.RISCV64.Linked (Scheduled SailRun)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)
open LeanRV64D

abbrev EndState := CPU × Machine
abbrev PolySail {scope : BorrowScope} (env : MemorySchedule scope.protected) :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env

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
    (path : Crypto.BlsFp2NegStandard.RISCV64.Path start s events t)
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
  apply blsg2negDecodeAtStarts m profile
  rw [show checkedBlsG2NegStarts = List.range riscvInstructions.length by decide +kernel]
  exact List.mem_range.mpr inside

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

private theorem keep_child {base : Addr} {sc : BorrowScope} {env : MemorySchedule sc.protected}
    {time : Nat} {start s out : CPU} {events : List (List Access)}
    (child : Crypto.BlsFp2NegStandard.RISCV64.ScheduledPath start env time s events out)
    (image : ScheduledCode env riscvInstructions base s) :
    ScheduledCode env riscvInstructions base out := by
  induction child with
  | nil => exact image
  | segment _ _ front _ ih => exact ih (keep_segment front image)

open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64
  (view view_mem view_register restrictMem restricted_read8 restricted_read64 restricted_exec restricted_scope poly_restore_replay)
open Crypto.Poly1305.RISCV64 (loaded)

structure AmbientInvocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  nativeImage : ∀ image : Image, loaded image.bytes (image.address base) cpu
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackRoom : 224 ≤ (cpu.reg 2#5).toNat
  inputAligned : (source cpu).toNat % 8 = 0
  outputAligned : (destination cpu).toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  inputExtent : (pointRegion (source cpu)).Valid
  outputExtent : (pointRegion (destination cpu)).Valid
  frameExtent : (frameRegion cpu).Valid
  imageExtent : ∀ image, (imageRegion base image).Valid
  poolExtent : (poolRegion base).Valid
  point : Valid (pointAt cpu.mem (source cpu))
  pool : Crypto.BlsFpNeg.RISCV64.Standard.memoryWords cpu (poolRegion base).base = Crypto.BlsFpNeg.modulusWords
  pointsDisjoint : (pointRegion (source cpu)).Disjoint (pointRegion (destination cpu))
  frameSource : (frameRegion cpu).Disjoint (pointRegion (source cpu))
  frameDestination : (frameRegion cpu).Disjoint (pointRegion (destination cpu))
  separation : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  nativeExecutable : ∀ image : Image, cpu.mem.canExec (image.address base) (byteLength image.bytes + 2) = true
  readable : ∀ p, (pointRegion (source cpu)).Contains p ∨ (frameRegion cpu).Contains p ∨ (poolRegion base).Contains p →
    cpu.mem.canRead p 1 = true
  writable : ∀ p, (scope base cpu).exclusive p → cpu.mem.canWrite p 1 = true

structure AmbientInvocation.Environment {base : Addr} (c : AmbientInvocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  entry : StateAgrees machine c.cpu
  placement : ∀ image : Image, ChunkCodePlacement image.bytes (image.address base) c.cpu.mem
  executable : ∀ (image : Image) tick s, s.mem.canExec (image.address base) (byteLength image.bytes + 2) = true →
    (schedule.advance tick s).canExec (image.address base) (byteLength image.bytes + 2) = true
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1


theorem AmbientInvocation.image_held {base : Addr} (c : AmbientInvocation base) (image : Image) (i : Nat)
    (hi : i < byteLength image.bytes + 2) : (scope base c.cpu).protected (image.address base + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨image, caller_region_contains_offset _ (c.imageExtent image) _ hi⟩)

theorem pointAt_restricted (sc : BorrowScope) (m : Arm64.Memory) (address : Addr) :
    pointAt (restrictMem sc m) address = pointAt m address := by
  simp only [pointAt, Crypto.BlsFp2Neg.ARM64.readCoefficients, Crypto.BlsFpNeg.ARM64.readWords, restricted_read64]

set_option maxRecDepth 16384 in
noncomputable def clipped {base : Addr} (c : AmbientInvocation base) : Invocation base where
  cpu := view (scope base c.cpu) c.cpu
  nativeImage := by
    intro image i hi
    simpa only [view_mem, restricted_read8] using c.nativeImage image i hi
  nativeExecutable := by
    intro image
    rw [view_mem, restricted_exec (fun i hi => c.image_held image i hi)]
    exact c.nativeExecutable image
  point := by simpa only [source, view_register, view_mem, pointAt_restricted] using c.point
  pool := by
    simpa only [Crypto.BlsFpNeg.RISCV64.Standard.memoryWords, view_mem, restricted_read64] using c.pool
  readable := by
    intro p h
    apply restrict_byte_read _ (c.readable p h)
    rcases h with src | stack | pool
    · exact .inl (.inr (.inr ⟨src, fun dst => c.pointsDisjoint p ⟨src, dst⟩⟩))
    · exact .inr (.inr stack)
    · exact .inl (.inr (.inl pool))
  writable := fun p h => restrict_byte_write h (c.writable p h)
  permissions := restricted_scope _ _
  pc := c.pc
  baseAligned := c.baseAligned
  stackAligned := c.stackAligned
  stackRoom := c.stackRoom
  inputAligned := c.inputAligned
  outputAligned := c.outputAligned
  returnAligned := c.returnAligned
  inputExtent := c.inputExtent
  outputExtent := c.outputExtent
  frameExtent := c.frameExtent
  imageExtent := c.imageExtent
  poolExtent := c.poolExtent
  pointsDisjoint := c.pointsDisjoint
  frameSource := c.frameSource
  frameDestination := c.frameDestination
  separation := c.separation

private theorem ambient_child_held {base : Addr} {c : AmbientInvocation base} {entered : CPU} (pc : entered.pc = calleeBase base) :
    Crypto.BlsFp2NegStandard.RISCV64.HoldsImage entered (scope base c.cpu) := by
  constructor
  intro image i inside
  cases image with
  | caller =>
    change (scope base c.cpu).protected (entered.pc + BitVec.ofNat 64 i)
    rw [pc]
    exact c.image_held .callee i inside
  | fpNeg =>
    change (scope base c.cpu).protected
      (entered.pc + BitVec.ofInt 64 Crypto.BlsFp2NegStandard.riscvReferenceDelta + BitVec.ofNat 64 i)
    rw [pc]
    exact c.image_held .coefficient i inside

private theorem ambient_child_place {base : Addr} {c : AmbientInvocation base} {entered : CPU} (pc : entered.pc = calleeBase base) (env : c.Environment) :
    Crypto.BlsFp2NegStandard.RISCV64.SailPlacement entered (scope base c.cpu) := by
  refine ⟨ambient_child_held (c := c) pc, ?_, env.ram⟩
  intro image
  cases image with
  | caller =>
    change RAMWindow entered.pc (byteLength Crypto.BlsFp2NegStandard.riscvInstructions + 2)
    rw [pc]
    exact (env.placement .callee).window
  | fpNeg =>
    change RAMWindow (entered.pc + BitVec.ofInt 64 Crypto.BlsFp2NegStandard.riscvReferenceDelta)
      (byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions + 2)
    rw [pc]
    exact (env.placement .coefficient).window

private theorem restore_child {start small serial : CPU} {sc : BorrowScope} {events : List (List Access)}
    (path : Crypto.BlsFp2NegStandard.RISCV64.Path start small events serial) (actual actualStart : CPU)
    (entered : small = view sc actual) (addresses : ∀ r : Crypto.BlsFp2NegStandard.RISCV64.Image, r.addr start = r.addr actualStart) :
    ∃ out, Crypto.BlsFp2NegStandard.RISCV64.Path actualStart actual events out ∧ serial = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, entered, fun _ _ => rfl⟩
  | segment image replay _ ih =>
    obtain ⟨mid, first, same, frame⟩ := Crypto.BlsFp6Mul.RISCV64.restore_replay replay actual entered
    obtain ⟨out, last, endpoint, outside⟩ := ih mid same
    rw [addresses image] at first
    exact ⟨out, .segment image first last, endpoint, fun p away => (outside p away).trans (frame p away)⟩

private theorem ambient_poly_exec_kept {bytes : List (Array UInt8)} {address keptBase : Addr} {s t : CPU}
    {code : List Op} {events : List (List Access)} (replay : Replay bytes address s code events t)
    {n : Nat} (codeExec : s.mem.canExec keptBase n = true) : t.mem.canExec keptBase n = true := by
  induction replay with
  | nil => exact codeExec
  | @step state middle op _ _ _ _ _ ih =>
    apply ih
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm (Op.permissions op state) (·.x)]
    exact codeExec


def AmbientSchedule {base : Addr} (c : AmbientInvocation base) (env : c.Environment)
    (events : List (List Access)) (out : EndState) : Prop :=
  SystemRegistersAgree env.machine out.2 ∧ StateAgrees out.2 out.1 ∧
  (∃ m₁ m₂ s₁ s₂ early middle late,
    PolySail env.schedule 0 env.machine c.cpu early m₁ s₁ ∧
    SailRun env.schedule early.length m₁ s₁ middle m₂ s₂ ∧
    PolySail env.schedule (early.length + middle.length) m₂ s₂ late out.2 out.1 ∧
    events = early ++ middle ++ late) ∧
  ∃ first second final early middle late,
    Replay riscvInstructions base c.cpu (wrapperPrefix ++ [call]) early first ∧
    Crypto.BlsFp2NegStandard.RISCV64.Path first first middle second ∧
    Replay riscvInstructions base second afterCall late final ∧
    events = early ++ middle ++ late ∧
    ∀ p, ¬(scope base c.cpu).exclusive p → final.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem Executed.ambient_scheduled {base : Addr} {c : AmbientInvocation base}
    {early mid late : List (List Access)} (run : Executed (clipped c) early mid late)
    (r : Ready (clipped c)) (env : c.Environment) :
    ∃ out, AmbientSchedule c env (early ++ mid ++ late) out ∧
      BorrowAgreement (scope base c.cpu).protected (complete (clipped c).cpu)
        (view (scope base c.cpu) out.1) ∧
      ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
        out.1.mem.cells p = c.cpu.mem.cells p := by
  obtain ⟨firstSerial, setup, firstEq, firstFrame⟩ := poly_restore_replay run.setup c.cpu rfl
  have atChild : firstSerial.pc = calleeBase base :=
    (congrArg CPU.pc firstEq).symm.trans r.pc
  obtain ⟨secondSerial, child, secondEq, childFrame⟩ :=
    restore_child run.child firstSerial firstSerial firstEq (by
      intro image
      have same := congrArg CPU.pc firstEq
      cases image <;> simp only [Crypto.BlsFp2NegStandard.RISCV64.Image.addr,
        Crypto.BlsFp2NegStandard.RISCV64.calleeAddr] <;> rw [same] <;> rfl)
  obtain ⟨serial, suffix, projected, lastFrame⟩ := poly_restore_replay run.suffix secondSerial secondEq
  have childPlaced : Crypto.BlsFp2NegStandard.RISCV64.Placed firstSerial firstSerial := by
    refine ⟨?_, ?_, ?_⟩
    · intro image i hi
      have loadedByte := run.childPlaced.image image i hi
      rw [firstEq] at loadedByte
      change UInt8.ofBitVec ((restrictMem (scope base c.cpu) firstSerial.mem).read8
        (image.addr firstSerial + BitVec.ofNat 64 i)) = _ at loadedByte
      rw [restricted_read8] at loadedByte
      exact loadedByte
    · intro image
      cases image with
      | caller =>
        change firstSerial.mem.canExec firstSerial.pc (byteLength Crypto.BlsFp2NegStandard.riscvInstructions + 2) = true
        rw [atChild]
        exact ambient_poly_exec_kept setup (c.nativeExecutable .callee)
      | fpNeg =>
        change firstSerial.mem.canExec (firstSerial.pc + BitVec.ofInt 64 Crypto.BlsFp2NegStandard.riscvReferenceDelta)
          (byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions + 2) = true
        rw [atChild]
        exact ambient_poly_exec_kept setup (c.nativeExecutable .coefficient)
    · intro image
      have even := run.childPlaced.even image
      rw [firstEq] at even
      cases image <;> exact even
  have pre (e) (he : e ∈ early) := run.allowed e (List.mem_append_left _ (List.mem_append_left _ he))
  have field (e) (he : e ∈ mid) := run.allowed e (List.mem_append_left _ (List.mem_append_right _ he))
  have last (e) (he : e ∈ late) := run.allowed e (List.mem_append_right _ he)
  have held (i : Nat) (hi : i < byteLength riscvInstructions) :
      (scope base c.cpu).protected (base + BitVec.ofNat 64 i) := c.image_held .wrapper i (by
        change i < byteLength riscvInstructions + 2
        omega)
  obtain ⟨s₁, first, firstView⟩ := setup.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (pre e he a ha)) held
  obtain ⟨s₂, middle, middleView⟩ := child.scheduled env.schedule early.length
    childPlaced (ambient_child_held (c := c) atChild) firstView field
  obtain ⟨s₃, final, finalView⟩ := suffix.scheduled env.schedule (early.length + mid.length)
    middleView (fun e he a ha => within_scope (last e he a ha)) held
  have code : ScheduledCode env.schedule riscvInstructions base c.cpu :=
    ⟨c.nativeImage .wrapper, env.placement .wrapper, held, env.executable .wrapper⟩
  have firstPlaced := first.placement code.image code.place code.held code.executable
    (fun e he a ha kind => data_window_of_scope (pre e he a ha) env.ram kind)
  obtain ⟨m₁, sailFirst, viewFirst, savedFirst⟩ :=
    first.to_sail firstPlaced wrapper_valid wrapper_certificate env.board env.entry
  obtain ⟨m₂, sailMiddle, viewMiddle, savedMiddle⟩ :=
    middle.to_sail (ambient_child_place atChild env) field (env.board.of_system savedFirst) viewFirst
  have leadingCode := (Crypto.BlsG1Neg.RISCV64.code_frame first).keep code
  have finalCode := keep_child middle leadingCode
  have finalPlaced := final.placement finalCode.image finalCode.place finalCode.held finalCode.executable
    (fun e he a ha kind => data_window_of_scope (last e he a ha) env.ram kind)
  have kept := savedFirst.trans savedMiddle
  obtain ⟨m₃, sailFinal, viewFinal, savedFinal⟩ :=
    final.to_sail finalPlaced wrapper_valid wrapper_certificate (env.board.of_system kept) viewMiddle

  have frame (p) (away : ¬(scope base c.cpu).exclusive p) :
      serial.mem.cells p = c.cpu.mem.cells p :=
    (lastFrame p away).trans ((childFrame p away).trans (firstFrame p away))
  have agreement : BorrowAgreement (scope base c.cpu).protected (complete (clipped c).cpu)
      (view (scope base c.cpu) s₃) := by
    rw [projected]
    refine ⟨finalView.pc, finalView.registers, ?_⟩
    intro p held
    simp only [view_mem, restrictMem]
    rw [finalView.memory p held]
  exact ⟨(s₃, m₃), ⟨kept.trans savedFinal, viewFinal,
    ⟨m₁, m₂, s₁, s₂, early, mid, late, sailFirst, sailMiddle, sailFinal, rfl⟩,
    firstSerial, secondSerial, serial, early, mid, late, setup, child, suffix, rfl, frame⟩,
    agreement, fun p held away => (finalView.memory p held).symm.trans (frame p away)⟩

end Crypto.BlsG2Neg.RISCV64
