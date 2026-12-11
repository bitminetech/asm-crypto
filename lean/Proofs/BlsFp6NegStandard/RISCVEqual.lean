import Proofs.BlsFp6NegStandard.RISCVInvocation
import Proofs.BlsFp6NegStandard.RISCVTrace
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.BlsFp6NegStandard.Limbs
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.BlsFp6NegStandard.RISCV64

open Crypto.BlsFp6Neg

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions OwnedTiming PlacedSailTransfer frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2Add.ARM64 (lowOutside original_words words_from_read)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

private theorem result_of {base : Addr} (c : Invocation base) {final out : CPU}
    (agree : BorrowAgreement (scopeAt c.cpu).protected final out)
    (native : Outcome c.cpu final)
    (reference : (readFp6 final.mem (destination c.cpu).base).values = expected c.cpu) :
    Result c out := by
  have sameWord (lane : Fin 3) :
      readFp2 out.mem (coefficientRegion (destination c.cpu).base lane).base =
        readFp2 final.mem (coefficientRegion (destination c.cpu).base lane).base := by
    apply fp2_bytes_agree _ _ (fp2_boundary c.boundary.dstValid lane)
    intro p held
    exact (agree.memory p (.inr (.inl (coefficient_in_full c.boundary.dstValid lane held)))).symm
  have words : readFp6 out.mem (destination c.cpu).base = readFp6 final.mem (destination c.cpu).base :=
    congrArg gatherFp6 (funext sameWord)
  have registers (r : Reg) : out.reg r = final.reg r := by simp only [CPU.reg, agree.registers]
  refine ⟨words.trans native.words, (registers _).trans native.statusCode, fun r h => (registers _).trans (native.fixed r h),
    (congrArg Coefficients.values words).trans reference,
    agree.pc.symm.trans native.pc, (registers _).trans native.stack,
    fun i => (registers _).trans (native.restored i), ?_⟩
  intro p held outside dst
  exact (agree.memory p held).symm.trans (native.frame p outside dst)

open Crypto.BlsFp6Mul.RISCV64
  (view view_mem view_register restrictMem restricted_scope restricted_read8 restricted_read64 restricted_exec)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)

structure AmbientInvocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  boundary : Boundary cpu
  placed : Placed cpu cpu
  codeExtent : ∀ r, (codeRegion cpu r).Valid
  separateResult : ∀ r, (destination cpu).Disjoint (codeRegion cpu r)
  separateStack : ∀ r, (stack cpu).Disjoint (codeRegion cpu r)
  leftAligned : Aligned (left cpu) 8
  tableAligned : Aligned (constants cpu) 8
  resultAligned : Aligned (destination cpu) 8
  stackAligned : Aligned (stack cpu) 16
  readableLeft : Readable (left cpu) cpu.mem
  readableTable : Readable (constants cpu) cpu.mem
  readableStack : Readable (stack cpu) cpu.mem
  writableResult : Writable (destination cpu) cpu.mem
  writableStack : Writable (stack cpu) cpu.mem


structure AmbientInvocation.Environment {base : Addr} (call : AmbientInvocation base) where
  schedule : MemorySchedule (scopeAt call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt call.cpu) (event tick state)

set_option maxRecDepth 14000 in
private noncomputable def clipped {base : Addr} (c : AmbientInvocation base) : Invocation base := by
  let sc := scopeAt c.cpu
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    boundary := ?_
    placed := ?_
    codeExtent := c.codeExtent
    separateResult := c.separateResult
    separateStack := c.separateStack
    leftAligned := c.leftAligned
    tableAligned := c.tableAligned
    resultAligned := c.resultAligned
    stackAligned := c.stackAligned
    readableLeft := fun p h => restrict_byte_read (.inl (.inr (.inl h))) (c.readableLeft p h)
    readableTable := fun p h => restrict_byte_read (.inl (.inr (.inr h))) (c.readableTable p h)
    readableStack := fun p h => restrict_byte_read (.inr (.inr h)) (c.readableStack p h)
    writableResult := fun p h => restrict_byte_write (.inl h) (c.writableResult p h)
    writableStack := fun p h => restrict_byte_write (.inr h) (c.writableStack p h)
    permissions := restricted_scope sc c.cpu.mem }
  · obtain ⟨a, b, d, l, t, sp, sl, so, sm, dm, separated, canonical, modulusMatch⟩ := c.boundary
    refine ⟨a, b, d, l, t, sp, sl, so, sm, dm, separated, ?_, ?_⟩
    · simpa only [readFp6, readFp2, readWords, left, view_register, view_mem, restricted_read64] using canonical
    · simpa only [readWords, constants, calleeAddr, view_mem, restricted_read64] using modulusMatch
  · refine ⟨?_, ?_, c.placed.even⟩
    · intro image i hi
      change UInt8.ofBitVec ((restrictMem sc c.cpu.mem).read8 (image.addr c.cpu + BitVec.ofNat 64 i)) = _
      rw [restricted_read8]
      exact c.placed.image image i hi
    · intro image
      change (restrictMem sc c.cpu.mem).canExec (image.addr c.cpu) (byteLength image.bytes + 2) = true
      rw [restricted_exec (scope := sc) (m := c.cpu.mem) (by
        intro i valid
        exact .inl (.inl ⟨image, caller_region_contains_offset _ (c.codeExtent image) _ valid⟩))]
      exact c.placed.exec image

private theorem Path.restore_call {start small serial : CPU} {sc : BorrowScope} {events : List (List Access)}
    (path : Path start small events serial) (actual actualStart : CPU)
    (entered : small = view sc actual) (addresses : ∀ r : Image, r.addr start = r.addr actualStart) :
    ∃ out, Path actualStart actual events out ∧ serial = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, entered, fun _ _ => rfl⟩
  | segment image replay _ ih =>
    obtain ⟨mid, first, same, frame⟩ := Crypto.BlsFp6Mul.RISCV64.restore_replay replay actual entered
    obtain ⟨out, last, endpoint, outside⟩ := ih mid same
    rw [addresses image] at first
    exact ⟨out, .segment image first last, endpoint, fun p away => (outside p away).trans (frame p away)⟩

structure AmbientResult {base : Addr} (c : AmbientInvocation base) (out : CPU) : Prop where
  exactWords : readFp6 out.mem (destination c.cpu).base = gatherFp6 (expectedCoefficient c.cpu)
  fieldValue : (readFp6 out.mem (destination c.cpu).base).values = ethlibReference (leftInput c.cpu).bytes
  canonical : (readFp6 out.mem (destination c.cpu).base).canonical
  statusCode : out.reg 10#5 = 0#64
  fixed : Fixed c.cpu out
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(destination c.cpu).Contains p → ¬(Crypto.BlsFp6NegStandard.RISCV64.stack c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem heldImage {base : Addr} (c : AmbientInvocation base) : HoldsImage c.cpu (scopeAt c.cpu) := by
  constructor
  intro image i hi
  exact .inl (.inl ⟨image, caller_region_contains_offset _ (c.codeExtent image) _ hi⟩)

def AmbientSchedule {base : Addr} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List (List Access)) (out : CPU) : Prop :=
  ScheduledPath c.cpu env.schedule 0 c.cpu seen out ∧
    ∃ serial, Path c.cpu c.cpu seen serial ∧
      ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

private theorem readFp2_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    readFp2 (view sc s).mem p = readFp2 s.mem p := by
  simp only [view_mem, readFp2, readWords, restricted_read64]

private theorem readFp6_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    readFp6 (view sc s).mem p = readFp6 s.mem p := by
  unfold readFp6
  apply congrArg gatherFp6
  funext lane
  exact readFp2_view sc s _

attribute [local irreducible] fullRun readFp6 expected expectedCoefficient in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem complete_call {base : Addr} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ out, AmbientSchedule c env (observation (clipped c).cpu) out ∧ AmbientResult c out ∧
      ∀ e ∈ observation (clipped c).cpu, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
  let d := clipped c
  have path : Path d.cpu d.cpu (observation d.cpu) (fullRun d.cpu) :=
    run d.cpu d.boundary d.placed d.access
  have rights : ∀ e ∈ observation d.cpu, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) :=
    path.borrowed_accesses d.permissions
  obtain ⟨serialState, actual, projected, outside⟩ := path.restore_call (sc := scopeAt c.cpu) c.cpu c.cpu rfl (fun r => by cases r <;> rfl)
  obtain ⟨out, schedule, agreement⟩ :=
    actual.scheduled env.schedule 0 c.placed (heldImage c) (BorrowAgreement.refl _ _) rights
  let viewed := view (scopeAt c.cpu) out
  have agrees : BorrowAgreement (scopeAt d.cpu).protected (fullRun d.cpu) viewed := by
    rw [projected]
    refine ⟨agreement.pc, agreement.registers, ?_⟩
    intro p held
    change (restrictMem (scopeAt c.cpu) serialState.mem).cells p = (restrictMem (scopeAt c.cpu) out.mem).cells p
    simp only [restrictMem]
    rw [agreement.memory p held]
  have serialValue : (readFp6 (fullRun d.cpu).mem (destination d.cpu).base).values = expected d.cpu := by
    unfold expected
    exact serial_reference d.cpu d.boundary
  have result : Result d viewed :=
    result_of d (final := fullRun d.cpu) (out := viewed) agrees (serial d.cpu d.boundary) serialValue
  have words : readFp6 viewed.mem (destination d.cpu).base =
      readFp6 out.mem (destination c.cpu).base := by
    exact readFp6_view (scopeAt c.cpu) out (destination c.cpu).base
  have expectedValue : expected d.cpu = expected c.cpu := by
    unfold expected leftInput
    exact congrArg (fun a : Coefficients => reference a.bytes)
      (readFp6_view (scopeAt c.cpu) c.cpu (left c.cpu).base)
  have resultWords : gatherFp6 (expectedCoefficient d.cpu) = gatherFp6 (expectedCoefficient c.cpu) := by
    apply congrArg gatherFp6
    funext lane
    unfold expectedCoefficient
    exact congrArg Crypto.BlsFp2NegStandard.negateCoefficients
      (readFp2_view (scopeAt c.cpu) c.cpu (coefficientRegion (left c.cpu).base lane).base)
  have canonicalInput : (leftInput c.cpu).canonical := by
    unfold leftInput readFp6 gatherFp6
    exact ⟨c.boundary.leftCanonical 0, c.boundary.leftCanonical 1, c.boundary.leftCanonical 2⟩
  have value : (readFp6 out.mem (destination c.cpu).base).values = ethlibReference (leftInput c.cpu).bytes := by
    rw [← words, result.fieldValue, expectedValue]
    unfold expected
    exact reference_eq_ethlib _ canonicalInput
  refine ⟨out, ⟨schedule, serialState, actual, outside⟩,
    ⟨words.symm.trans (result.exactWords.trans resultWords), value, output_canonical canonicalInput value,
      result.statusCode, result.fixed, result.returns, result.stack, result.saved, ?_⟩, rights⟩
  intro p held dst stk
  exact (agreement.memory p held).symm.trans (outside p (fun h => h.elim dst stk))

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := AmbientInvocation
  Environment := AmbientInvocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {_base} c => scopeAt c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := AmbientResult
  stepBound := fun _ => 565
  scheduled := fun c env events out => AmbientSchedule c env events out
  costed := fun {_base} c env profile events out cost =>
    AmbientSchedule c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

private theorem recorded {base : Addr} (c : AmbientInvocation base) {events : List (List Access)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (scopeAt c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he a member

private theorem observation_count (s : CPU) : (observation s).length = 565 := by
  simp only [observation, Crypto.BlsFp2NegStandard.RISCV64.observation, List.length_append, observations_length]
  decide +kernel

private theorem complete : specification.Complete := by
  intro base c env
  obtain ⟨out, path, result, rights⟩ := complete_call c env
  refine ⟨out, observation (clipped c).cpu, path, ?_, result, recorded c rights⟩
  change (observation (clipped c).cpu).length ≤ 565
  rw [observation_count]

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, allowedA⟩ := complete_call a envA
  obtain ⟨outB, pathB, _, allowedB⟩ := complete_call b envB
  have sameViewed : SamePublic (clipped a).cpu (clipped b).cpu := by
    change SamePublic a.cpu b.cpu at same
    exact ⟨same.pc, same.sp, same.link, same.output, same.left⟩
  have agree := public_trace (clipped a).boundary (clipped b).boundary sameViewed
  rw [← agree] at pathB allowedB
  exact ⟨outA, outB, observation (clipped a).cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩,
    recorded a allowedA, recorded b allowedB⟩

structure SailEnvironment {base : Addr} (c : AmbientInvocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement c.cpu (scopeAt c.cpu)

def sailTransfer : PlacedSailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    SailRun env.legacy.schedule 0 env.machine call.cpu events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path owned
    exact path.1.to_sail env.placement
      (fun e he a ha => owned e he (memoryEvent a) (List.mem_map_of_mem ha)) env.board env.initial

namespace bls_fp6_neg

def requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete timing (fun _ _ => 1) (fun h => h.1)

#print axioms equal
end bls_fp6_neg
end Crypto.BlsFp6NegStandard.RISCV64
