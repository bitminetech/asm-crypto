import Proofs.Ed25519PointDecode.ARM64FullCall
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open PointEncode (Encoding)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent BorrowEnvironment
  CPUProjection SameCellsOn projection_pc projection_sp projection_read64 projection_status)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped view_reg view_mem code_view restrict_byte_read
  restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read restricted_write restricted_read64)
open Crypto.X25519.Add (fieldRegion)
open Crypto.X25519.Add.ARM64 (readWords)

structure Ownership (base : BitVec 64) (scope : BorrowScope) (s : State) : Prop where
  storage : ∀ p, (storageArea s).Contains p → scope.exclusive p
  input : ∀ p, (inputArea s).Contains p → scope.protected p
  output : ∀ p, (callerOutput s).Contains p → scope.exclusive p
  literal : ∀ off, LiteralSlot off → ∀ p, (literalField base off).Contains p → scope.protected p
  code : ∀ r i, i < (imageAt base r).code.length →
    scope.protected ((imageAt base r).base + BitVec.ofNat 64 i)

theorem viewField (scope : BorrowScope) (s : State) (base : BitVec 64) :
    fieldAt (view scope s) base = fieldAt s base := by
  simp only [fieldAt, readWords, view_mem, restricted_read64]

theorem addressView (scope : BorrowScope) (s : State) :
    addressState (view scope s) = view scope (addressState s) := by
  cases s
  rfl

theorem RangeInvocation.viewed {base : BitVec 64} {scope : BorrowScope} {s : State}
    (g : CallerGeometry base s) (owned : Ownership base scope s) : RangeInvocation (view scope s) := by
  let c := g.range
  have savedFits : (savedArea s).Valid := by
    rw [saveSlice]
    exact slice_valid g.storage (by decide : 608 + 96 ≤ 704) (by decide)
  have yFits : (fieldRegion (frameArea s).base).Valid := by
    simpa only [slice, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      slice_valid c.frameFits (by decide : 0 + 32 ≤ 448) (by decide)
  have save (i : Fin 12) (j : Nat) (fit : j < 8) :
      scope.exclusive ((s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) + BitVec.ofNat 64 j) := by
    apply owned.storage
    apply saveInside g.storage
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine regionMember (savedArea s) savedFits _ ?_
    change 8 * i.val + j < 96
    have := i.isLt
    omega
  have ordinate (i : Fin 4) (j : Nat) (fit : j < 8) :
      scope.exclusive ((s.sp - 448#64 + BitVec.ofNat 64 (8 * i.val)) + BitVec.ofNat 64 j) := by
    apply owned.storage
    apply frameInside g.storage
    apply ordinateInFrame c
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine regionMember (fieldRegion (frameArea s).base) yFits _ ?_
    change 8 * i.val + j < 32
    have := i.isLt
    omega
  have input (i : Fin 4) (j : Nat) (fit : j < 8) :
      scope.protected ((s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) + BitVec.ofNat 64 j) := by
    apply owned.input
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine regionMember (inputArea s) c.inputFits _ ?_
    change 8 * i.val + j < 32
    have := i.isLt
    omega
  refine ⟨c.aligned, c.frameAligned, c.localsAligned, c.frameFits, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [inputArea, view_reg] using c.inputFits
  · simpa only [inputArea, view_reg, show frameArea (view scope s) = frameArea s from rfl] using c.frameInput
  · intro i
    exact (restricted_write (save i)).trans (c.saveWrite i)
  · intro i
    exact (restricted_read fun j fit => Or.inr (save i j fit)).trans (c.saveRead i)
  · intro i
    rw [view_reg, view_mem]
    exact (restricted_read (input i)).trans (c.inputRead i)
  · intro i
    exact (restricted_write (ordinate i)).trans (c.ordinateWrite i)

theorem CallerGeometry.viewed {base : BitVec 64} {scope : BorrowScope} {s : State}
    (g : CallerGeometry base s) (owned : Ownership base scope s) : CallerGeometry base (view scope s) := by
  let workspace := addressState s
  have sp : workspace.sp = (frameArea s).base := addressState_sp s
  have slotHeld (p : BitVec 64) (h : (localSlots workspace).Contains p) := owned.storage p
    (nestedInside g.storage sp p (.inl h))
  have mulHeld (p : BitVec 64) (h : (mulScratch workspace).Contains p) := owned.storage p
    (nestedInside g.storage sp p (.inr (.inl h)))
  have powHeld (p : BitVec 64) (h : (Crypto.Ed25519.FePow.ARM64.stackArea workspace).Contains p) := owned.storage p
    (nestedInside g.storage sp p (.inr (.inr h)))
  have area : resultArea (view scope workspace) = callerOutput s := by
    unfold resultArea callerOutput
    rw [view_reg, addressState_output]
  have code (r : Routine) (loaded : (imageAt base r).CodeLoaded workspace.mem) :
      (imageAt base r).CodeLoaded (view scope workspace).mem := code_view loaded (owned.code r)
  have cite (r : Routine) (area : Region) (t : ChildText (imageAt base r) area workspace) :
      ChildText (imageAt base r) area (view scope workspace) :=
    ⟨code r t.code, t.fits, t.outsideStack⟩
  have fields : PrefixContext base (view scope workspace) := {
    slots := ⟨g.fields.slots.stackFits, g.fields.slots.stackAligned,
      fun p h => restrict_byte_read (.inr (slotHeld p h)) (g.fields.slots.stackRead p h),
      fun p h => restrict_byte_write (slotHeld p h) (g.fields.slots.stackWrite p h),
      g.fields.slots.baseAligned, g.fields.slots.literalFits,
      fun off valid p h => restrict_byte_read (owned.literal off valid p h) (g.fields.slots.literalRead off valid p h),
      g.fields.slots.stackLiteral⟩
    wrapper := code .decoder g.fields.wrapper
    mul := cite _ _ g.fields.mul
    add := cite _ _ g.fields.add
    sub := cite _ _ g.fields.sub
    freeze := cite _ _ g.fields.freeze
    pow := cite _ _ g.fields.pow
    mulScratch := ⟨g.fields.mulScratch.extent, g.fields.mulScratch.beforeLocals,
      g.fields.mulScratch.outsideLiteral, g.fields.mulScratch.outsideCode,
      fun p h => restrict_byte_read (.inr (mulHeld p h)) (g.fields.mulScratch.read p h),
      fun p h => restrict_byte_write (mulHeld p h) (g.fields.mulScratch.write p h)⟩
    powScratch := ⟨g.fields.powScratch.fits, g.fields.powScratch.locals, g.fields.powScratch.wrapper,
      g.fields.powScratch.multiplier, g.fields.powScratch.exponent, g.fields.powScratch.coefficient,
      g.fields.powScratch.sqrtMinusOne,
      fun p h => restrict_byte_read (.inr (powHeld p h)) (g.fields.powScratch.read p h),
      fun p h => restrict_byte_write (powHeld p h) (g.fields.powScratch.write p h)⟩ }
  have originalArea : resultArea (view scope workspace) = resultArea workspace := by simp only [resultArea, view_reg]
  have place : ResultPlacement base (view scope workspace) := {
    fits := originalArea.symm ▸ g.result.fits
    aligned := originalArea.symm ▸ g.result.aligned
    locals := originalArea.symm ▸ g.result.locals
    code := originalArea.symm ▸ g.result.code
    stack := originalArea.symm ▸ g.result.stack
    writes := fun p h => restrict_byte_write (owned.output p (area ▸ h)) (g.result.writes p (originalArea ▸ h)) }
  exact ⟨RangeInvocation.viewed g owned, g.storage,
    by simpa only [callerOutput, view_reg, show storageArea (view scope s) = storageArea s from rfl] using g.outputSeparate,
    by rw [addressView]; exact fields,
    by rw [addressView]; exact place,
    g.literalSeparate, fun off fit => (viewField _ _ _).trans (g.literals off fit)⟩


theorem exactExclusive {sc : BorrowScope} (m : Arm64.Memory) (p : BitVec 64) (held : sc.exclusive p) :
    (restrictMem sc m).cells p = m.cells p := by
  have present : sc.protected p := .inr held
  unfold restrictMem
  cases h : m.cells p with
  | none => simp [h]
  | some cell =>
    rcases cell with ⟨perm, data⟩
    cases perm with
    | none => simp [restrictPerm, h, present]
    | some flags => cases flags <;> simp [restrictPerm, h, present, held]

structure ScheduledDecode (base : BitVec 64) (scope : BorrowScope) (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) (s : FramedCPU) (out : FramedCPU) (events : List InstructionObservation)
    (result : Option (Encoding × Encoding × Encoding × Encoding)) : Prop where
  count : events.length ≤ instructionBound
  native : LinkedSchedule (imageAt base) env tick s.cpu events out.cpu
  serial : ∃ finish, LinkedExecution (imageAt base) s.cpu events finish ∧
    CPUProjection finish = CPUProjection out.cpu ∧ SameCellsOn scope.protected finish.mem out.cpu.mem
  observed : ReturnedTrace base ⟨view scope s.cpu, s.fpcr⟩ result.isSome events
  owned : ∀ e ∈ events, CallAccess scope (observedAccessEvent e)
  fpcr : out.fpcr = s.fpcr
  live : out.cpu.status = .Running
  pc : out.cpu.pc = s.cpu.readReg64 .lr
  sp : out.cpu.sp = s.cpu.sp
  restored : ∀ i : Fin 12, out.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    s.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)
  status : out.cpu.readReg64 .x0 = if result.isSome then 0#64 else 5#64
  point : ∀ x y z t, result = some (x, y, z, t) →
    fieldAt out.cpu (s.cpu.readReg64 .x1) = x ∧ fieldAt out.cpu (s.cpu.readReg64 .x1 + 32#64) = y ∧
    fieldAt out.cpu (s.cpu.readReg64 .x1 + 64#64) = z ∧ fieldAt out.cpu (s.cpu.readReg64 .x1 + 96#64) = t
  keeps : ∀ p, scope.protected p → ¬(storageArea s.cpu).Contains p →
    (result.isNone ∨ ¬(callerOutput s.cpu).Contains p) → out.cpu.mem.cells p = s.cpu.mem.cells p

attribute [local irreducible] decodeCalls in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem CallerGeometry.decodeFromOriginal {base : BitVec 64} {scope : BorrowScope} {s : FramedCPU}
    (g : CallerGeometry base s.cpu) (own : Ownership base scope s.cpu) (pc : s.cpu.pc = base)
    (live : s.cpu.status = .Running) (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out events, ScheduledDecode base scope env tick s out events (decodeCalls (rawEncoding s.cpu)) := by
  let clipped : FramedCPU := ⟨view scope s.cpu, s.fpcr⟩
  have clippedGeometry := g.viewed own
  obtain ⟨body, _, baked⟩ := clippedGeometry.decodeBody (s := clipped) pc live
  obtain ⟨finished, events, returned⟩ := baked.returnToCaller clippedGeometry
  have reads : rawEncoding clipped.cpu = rawEncoding s.cpu := by
    change fieldAt (view scope s.cpu) ((view scope s.cpu).readReg64 .x0) = _
    rw [view_reg, viewField]
    rfl
  rw [reads] at returned
  have scopeGrants : Crypto.HMACSHA256.ARM64.ScopedPermissions scope clipped.cpu.mem := view_scoped _ _
  have owned := returned.native.borrowed_accesses scopeGrants
  obtain ⟨serial, native, seen, untouched⟩ := restore_linked_path returned.native s.cpu rfl
  obtain ⟨actual, schedule, registers, cells⟩ :=
    native.scheduled_owned env owned tick s.cpu rfl (fun _ _ => rfl)
  have viewProjection : CPUProjection (view scope serial) = CPUProjection serial := by cases serial; rfl
  have cpu : CPUProjection finished.cpu = CPUProjection actual :=
    (congrArg CPUProjection seen).trans (viewProjection.trans registers)
  have reg (r : Reg) : actual.readReg64 r = finished.cpu.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun st => st.readReg64 r) cpu).symm
  have resultGeometry : (callerOutput s.cpu).Valid := by
    have area : resultArea (addressState s.cpu) = callerOutput s.cpu := result_eq (addressState_output _)
    exact area ▸ g.result.fits
  have bytes (off : Nat) (fit : off + 32 ≤ 128) :
      fieldAt actual (s.cpu.readReg64 .x1 + BitVec.ofNat 64 off) =
        fieldAt finished.cpu (s.cpu.readReg64 .x1 + BitVec.ofNat 64 off) := by
    have valid := slice_valid resultGeometry fit (by decide)
    have value : fieldAt actual (slice (callerOutput s.cpu) off 32).base =
        fieldAt serial (slice (callerOutput s.cpu) off 32).base := by
      apply Crypto.Ed25519.PointEncode.ARM64.heldField valid rfl
      intro p inField
      have inArea := Crypto.Ed25519.PointEncode.ARM64.slice_inside resultGeometry fit (by decide) p inField
      exact (cells p (.inr (own.output p inArea))).symm
    rw [seen, viewField]
    exact value
  refine ⟨⟨actual, finished.fpcr⟩, events, returned.count, schedule, ⟨serial, native, registers, cells⟩,
    returned.observed, owned, returned.fpcr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg State.status cpu).symm.trans returned.live
  · exact (congrArg State.pc cpu).symm.trans returned.pc
  · exact (congrArg State.sp cpu).symm.trans returned.sp
  · intro i
    exact (reg _).trans (returned.restored i)
  · exact (reg _).trans returned.status
  · intro x y z t result
    obtain ⟨vx, vy, vz, vt⟩ := returned.point x y z t result
    rw [show clipped.cpu.readReg64 .x1 = s.cpu.readReg64 .x1 from view_reg ..] at vx vy vz vt
    have xBytes := bytes 0 (by decide)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at xBytes
    exact ⟨xBytes.trans vx, (bytes 32 (by decide)).trans vy,
      (bytes 64 (by decide)).trans vz, (bytes 96 (by decide)).trans vt⟩
  · intro p protect stack output
    refine (cells p protect).symm.trans ?_
    by_cases exclusive : scope.exclusive p
    · have same := returned.keeps p stack output
      change finished.cpu.mem.cells p = (restrictMem scope s.cpu.mem).cells p at same
      rw [seen, view_mem, exactExclusive _ _ exclusive, exactExclusive _ _ exclusive] at same
      exact same
    · exact untouched p exclusive


/-- The decoder operates on public compressed encodings. The caller may change the
environment and the unborrowed memory without changing the decoder observations. -/
theorem CallerGeometry.pairedSchedules {base : BitVec 64} {scope : BorrowScope} {s t : FramedCPU}
    (g : CallerGeometry base s.cpu) (own : Ownership base scope s.cpu) (pc : s.cpu.pc = base)
    (live : s.cpu.status = .Running) (sameCPU : CPUProjection s.cpu = CPUProjection t.cpu)
    (sameBorrowed : SameCellsOn scope.protected s.cpu.mem t.cpu.mem)
    (left right : BorrowEnvironment scope (fun _ => True)) (a b : Nat) :
    ∃ outS outT events, LinkedSchedule (imageAt base) left a s.cpu events outS ∧
      LinkedSchedule (imageAt base) right b t.cpu events outT := by
  obtain ⟨outS, events, outcome⟩ := g.decodeFromOriginal own pc live left a
  obtain ⟨serial, run, _, _⟩ := outcome.serial
  obtain ⟨outT, scheduled, _, _⟩ := run.scheduled_owned right outcome.owned b t.cpu sameCPU sameBorrowed
  exact ⟨outS.cpu, outT, events, outcome.native, scheduled⟩


/-- Independent caller states and schedules agree on the complete ARM64 observation
stream when their compressed input and public addresses agree. -/
theorem CallerGeometry.pairedPublic {base : BitVec 64} {scopeL scopeR : BorrowScope}
    {s t : FramedCPU} (g : CallerGeometry base s.cpu) (h : CallerGeometry base t.cpu)
    (ownL : Ownership base scopeL s.cpu) (ownR : Ownership base scopeR t.cpu)
    (pcL : s.cpu.pc = base) (pcR : t.cpu.pc = base)
    (liveL : s.cpu.status = .Running) (liveR : t.cpu.status = .Running)
    (sp : s.cpu.sp = t.cpu.sp) (src : s.cpu.readReg64 .x0 = t.cpu.readReg64 .x0)
    (dst : s.cpu.readReg64 .x1 = t.cpu.readReg64 .x1)
    (link : s.cpu.readReg64 .lr = t.cpu.readReg64 .lr) (bytes : rawEncoding s.cpu = rawEncoding t.cpu)
    (left : BorrowEnvironment scopeL (fun _ => True)) (right : BorrowEnvironment scopeR (fun _ => True))
    (a b : Nat) :
    ∃ outS outT events,
      ScheduledDecode base scopeL left a s outS events (decodeCalls (rawEncoding s.cpu)) ∧
      ScheduledDecode base scopeR right b t outT events (decodeCalls (rawEncoding t.cpu)) := by
  obtain ⟨outS, seenS, first⟩ := g.decodeFromOriginal ownL pcL liveL left a
  obtain ⟨outT, seenT, second⟩ := h.decodeFromOriginal ownR pcR liveR right b
  have observed := second.observed
  have success : (decodeCalls (rawEncoding t.cpu)).isSome = (decodeCalls (rawEncoding s.cpu)).isSome := by
    rw [bytes]
  rw [success] at observed
  have leftRaw : rawEncoding (view scopeL s.cpu) = rawEncoding s.cpu := by
    unfold rawEncoding
    rw [view_reg, viewField]
  have rightRaw : rawEncoding (view scopeR t.cpu) = rawEncoding t.cpu := by
    unfold rawEncoding
    rw [view_reg, viewField]
  have canonical : canonicalInteger (view scopeL s.cpu) = canonicalInteger (view scopeR t.cpu) := by
    rw [← rawEncoding_value, ← rawEncoding_value, leftRaw, rightRaw, bytes]
  have same := first.observed.paired observed (g.viewed ownL).range (h.viewed ownR).range
    (pcL.trans pcR.symm) sp src dst canonical link
  exact ⟨outS, outT, seenS, first, same.symm ▸ second⟩

open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar multiplyAllScalar freezeAllScalar powerAllScalar)

theorem routineAllScalar (base : BitVec 64) (r : Routine) : allFetchesScalar (imageAt base r) = true := by
  cases r with
  | decoder => exact decoderAllScalar base
  | child op =>
    cases op with
    | mul => exact multiplyAllScalar _
    | add => exact addAllScalar _
    | sub => exact subtractAllScalar _
    | freeze => exact freezeAllScalar _
    | pow => exact powerAllScalar _

theorem CallerGeometry.fpcrFromOriginal {base : BitVec 64} {s : State}
    (g : CallerGeometry base s) (pc : s.pc = base) (live : s.status = .Running) (fpcr : BitVec 32) :
    ∃ final events, DecoderReturned base ⟨s, fpcr⟩ final events (decodeCalls (rawEncoding s)) ∧
      FramedLinked (imageAt base) ⟨s, fpcr⟩ events final := by
  obtain ⟨mid, _, checked⟩ := g.decodeBody (s := ⟨s, fpcr⟩) pc live
  obtain ⟨final, events, returned⟩ := checked.returnToCaller g
  have path := frameLinked returned.native (routineAllScalar base) fpcr
  have stable : final.fpcr = fpcr := returned.fpcr
  have finalEq : (⟨final.cpu, fpcr⟩ : FramedCPU) = final := by
    cases final
    simp only at stable
    rw [stable]
  exact ⟨final, events, returned, finalEq ▸ path⟩

end Crypto.Ed25519.PointDecode.ARM64
