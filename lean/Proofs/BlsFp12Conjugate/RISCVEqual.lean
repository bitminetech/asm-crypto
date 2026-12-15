import Proofs.BlsFp12Conjugate.RISCVInvocation
import Proofs.BlsFp12Conjugate.RISCVTrace
import Proofs.BlsFp12Conjugate.RISCVResult
import Proofs.BlsFp12Conjugate.Values
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp12Conjugate.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer frameSlot)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

open Crypto.BlsFp6Mul.RISCV64
  (view view_mem view_register restrictMem restricted_scope restricted_read8 restricted_read64 restricted_exec)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp6NegStandard.RISCV64 (Fixed)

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

private theorem readLimbs_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    readLimbs (view sc s).mem p = readLimbs s.mem p :=
  congrArg₂ Limbs.mk (Crypto.BlsFp12Mul.ARM64.readFp6_view _ _ _)
    (Crypto.BlsFp12Mul.ARM64.readFp6_view _ _ _)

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
    readableLeft := fun p h => restrict_byte_read (.inl (.inr ⟨.inl h, fun output => c.boundary.separate p ⟨output, h⟩,
        fun stack => c.boundary.stackInput p ⟨stack, h⟩⟩)) (c.readableLeft p h)
    readableTable := fun p h => restrict_byte_read (.inl (.inr ⟨.inr h, fun output => c.boundary.outputConstants p ⟨output, h⟩,
        fun stack => c.boundary.stackConstants p ⟨stack, h⟩⟩)) (c.readableTable p h)
    readableStack := fun p h => restrict_byte_read (.inr (.inr h)) (c.readableStack p h)
    writableResult := fun p h => restrict_byte_write (.inl h) (c.writableResult p h)
    writableStack := fun p h => restrict_byte_write (.inr h) (c.writableStack p h)
    permissions := restricted_scope sc c.cpu.mem }
  · obtain ⟨a, b, d, l, t, sp, sl, so, sm, dm, separated, canonical, modulusMatch⟩ := c.boundary
    refine ⟨a, b, d, l, t, sp, sl, so, sm, dm, separated, ?_, ?_⟩
    · exact (readLimbs_view sc c.cpu (input c.cpu)).symm ▸ canonical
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

structure Result {base : Addr} (c : AmbientInvocation base) (out : CPU) : Prop where
  exactWords : readLimbs out.mem (output c.cpu) = conjugated (readLimbs c.cpu.mem (input c.cpu))
  fieldValue : (readLimbs out.mem (output c.cpu)).values = ethlibReference (readLimbs c.cpu.mem (input c.cpu)).bytes
  canonical : (readLimbs out.mem (output c.cpu)).canonical
  statusCode : out.reg 10#5 = 0#64
  fixed : Fixed c.cpu out
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem heldImage {base : Addr} (c : AmbientInvocation base) : HoldsImage c.cpu (scopeAt c.cpu) := by
  constructor
  intro image i hi
  exact .inl (.inl ⟨image, caller_region_contains_offset _ (c.codeExtent image) _ hi⟩)

def AmbientSchedule {base : Addr} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List (List Access)) (out : CPU) : Prop :=
  ScheduledPath c.cpu env.schedule 0 c.cpu seen out ∧
    ∃ serial, Path c.cpu c.cpu seen serial ∧
      ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

private theorem output_agrees {base : Addr} {c : AmbientInvocation base} {s t : CPU}
    (agree : BorrowAgreement (scopeAt c.cpu).protected s t) :
    readLimbs s.mem (output c.cpu) = readLimbs t.mem (output c.cpu) := by
  unfold readLimbs
  apply congrArg₂ Limbs.mk
  · rw [readFp6_common s.mem, readFp6_common t.mem]
    apply readFp6_agree _ _ _ (low_valid c.boundary.outputValid)
    exact fun p hit => agree.memory p (.inr (.inl (held_low hit)))
  · rw [readFp6_common s.mem, readFp6_common t.mem]
    apply readFp6_agree _ _ _ (high_valid c.boundary.outputValid)
    exact fun p hit => agree.memory p (.inr (.inl (held_high c.boundary.outputValid hit)))

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem complete_call {base : Addr} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ out, AmbientSchedule c env (observation (clipped c).cpu) out ∧ Result c out ∧
      ∀ e ∈ observation (clipped c).cpu, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
  let d := clipped c
  have path := run d.cpu d.boundary d.placed d.access
  have rights : ∀ e ∈ observation d.cpu, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) :=
    path.borrowed_accesses d.permissions
  obtain ⟨serial, actual, projected, frame⟩ := path.restore_call (sc := scopeAt c.cpu) c.cpu c.cpu
    rfl (fun r => by cases r <;> rfl)
  obtain ⟨out, schedule, agree⟩ :=
    actual.scheduled env.schedule 0 c.placed (heldImage c) (BorrowAgreement.refl _ _) rights
  have p := prepare_effect d.cpu d.boundary.outputValid d.boundary.sourceValid (.inr d.boundary.separate)
    (entered_effect d.cpu)
  have ready := ready_callee d.cpu d.boundary p
  have done := after_neg d.cpu ready
  have fin := serial_abi d.cpu d.boundary p ready done
  have words := serial_words d.cpu d.boundary p ready done fin
  have exactWords : readLimbs out.mem (output c.cpu) = conjugated (readLimbs c.cpu.mem (input c.cpu)) := by
    change readLimbs (complete d.cpu).mem (output c.cpu) =
      conjugated (readLimbs (view (scopeAt c.cpu) c.cpu).mem (input c.cpu)) at words
    rw [readLimbs_view, projected, readLimbs_view] at words
    exact (output_agrees (c := c) agree).symm.trans words
  have endpointPC : (complete d.cpu).pc = out.pc := by
    rw [projected]
    exact agree.pc
  have reg (r : Reg) : out.reg r = (complete d.cpu).reg r := by
    rw [projected, view_register]
    simp only [CPU.reg, agree.registers]
  exact ⟨out, ⟨schedule, serial, actual, frame⟩,
    ⟨exactWords, (congrArg Limbs.values exactWords).trans (conjugated_value _ c.boundary.canonicalInput),
      exactWords.symm ▸ conjugated_canonical _ c.boundary.canonicalInput,
      (reg _).trans fin.statusCode, fun r h => (reg r).trans (fin.fixed r h),
      endpointPC.symm.trans fin.pc, (reg _).trans fin.stack, fun i => (reg _).trans (fin.saved i),
      fun addr held outside => (agree.memory addr held).symm.trans (frame addr outside)⟩, rights⟩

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
  result := Result
  stepBound := fun _ => 818
  scheduled := fun c env events out => AmbientSchedule c env events out
  costed := fun c env profile events out cost =>
    AmbientSchedule c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

private theorem recorded {base : Addr} (c : AmbientInvocation base) {events : List (List Access)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (scopeAt c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he a member

private theorem loop_count (s : CPU) (n : Nat) : (loopObservations s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [loopObservations, List.length_append, observations_length, ih, Nat.mul_succ]
    rfl

set_option maxRecDepth 20000 in
private theorem observation_count (s : CPU) : (observation s).length = 818 := by
  simp only [observation, loop_count, Crypto.BlsFp6NegStandard.RISCV64.observation,
    Crypto.BlsFp2NegStandard.RISCV64.observation, List.length_append, observations_length]
  decide +kernel

private theorem serial_call {base : Addr} (c : AmbientInvocation base) :
    ∃ out, Path c.cpu c.cpu (observation (clipped c).cpu) out ∧ Result c out ∧
      ∀ p, ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p := by
  let d := clipped c
  have path := run d.cpu d.boundary d.placed d.access
  obtain ⟨out, actual, projected, frame⟩ := path.restore_call (sc := scopeAt c.cpu) c.cpu c.cpu
    rfl (fun r => by cases r <;> rfl)
  have p := prepare_effect d.cpu d.boundary.outputValid d.boundary.sourceValid (.inr d.boundary.separate)
    (entered_effect d.cpu)
  have ready := ready_callee d.cpu d.boundary p
  have done := after_neg d.cpu ready
  have fin := serial_abi d.cpu d.boundary p ready done
  have words := serial_words d.cpu d.boundary p ready done fin
  change readLimbs (complete d.cpu).mem (output c.cpu) =
    conjugated (readLimbs (view (scopeAt c.cpu) c.cpu).mem (input c.cpu)) at words
  rw [readLimbs_view, projected, readLimbs_view] at words
  have reg (r : Reg) : out.reg r = (complete d.cpu).reg r := by rw [projected,view_register]
  have pc : out.pc = (complete d.cpu).pc := by rw [projected]; rfl
  exact ⟨out,actual,⟨words,(congrArg Limbs.values words).trans (conjugated_value _ c.boundary.canonicalInput),
    words.symm ▸ conjugated_canonical _ c.boundary.canonicalInput,
    (reg _).trans fin.statusCode,fun r h => (reg r).trans (fin.fixed r h),
    pc.trans fin.pc,(reg _).trans fin.stack,fun i => (reg _).trans (fin.saved i),
    fun addr _ outside => frame addr outside⟩,frame⟩

theorem serial_pair {base : Addr} (a b : AmbientInvocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ s t events, events.length = 818 ∧ Path a.cpu a.cpu events s ∧ Path b.cpu b.cpu events t ∧
      Result a s ∧ Result b t ∧
      (∀ p, ¬(scopeAt a.cpu).exclusive p → s.mem.cells p = a.cpu.mem.cells p) ∧
      (∀ p, ¬(scopeAt b.cpu).exclusive p → t.mem.cells p = b.cpu.mem.cells p) := by
  obtain ⟨s,first,x,u⟩ := serial_call a
  obtain ⟨t,second,y,v⟩ := serial_call b
  have sameViewed : SamePublic (clipped a).cpu (clipped b).cpu :=
    ⟨same.pc, same.sp, same.link, same.output, same.left⟩
  rw [← public_trace (clipped a).boundary (clipped b).boundary sameViewed] at second
  exact ⟨s,t,_,observation_count _,first,second,x,y,u,v⟩

private theorem complete_execution : specification.Complete := by
  intro base c env
  obtain ⟨out, path, result, rights⟩ := complete_call c env
  refine ⟨out, observation (clipped c).cpu, path, ?_, result, recorded c rights⟩
  change (observation (clipped c).cpu).length ≤ 818
  rw [observation_count]

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, allowedA⟩ := complete_call a envA
  obtain ⟨outB, pathB, _, allowedB⟩ := complete_call b envB
  have sameViewed : SamePublic (clipped a).cpu (clipped b).cpu :=
    ⟨same.pc, same.sp, same.link, same.output, same.left⟩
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

namespace bls_fp12_conjugate

def requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete_execution timing (fun _ _ => 1) (fun h => h.1)

#print axioms equal
end bls_fp12_conjugate
end Crypto.BlsFp12Conjugate.RISCV64
