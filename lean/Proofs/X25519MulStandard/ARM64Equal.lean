import Reference.X25519MulStandard
import Proofs.X25519MulStandard.ARM64Replay
import Proofs.Ed25519FeMul.ARM64AmbientSchedule
import Proofs.AES128CTR.ARM64Timing
import Proofs.BorrowedState
import Proofs.X25519Add.Borrow
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.X25519.Mul.Standard.ARM64


open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Word Words Words.bytes fieldRegion scope)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted localInstruction local_permissions)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.AES128CTR.ARM64 (TimingProfile instructionUnits)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved)

def imageRegion (base : Address) : Region := ⟨base, 592⟩
def resultAddr (s : Arm64.State) := s.readReg64 .x2
def leftAddr (s : Arm64.State) := s.readReg64 .x0
def rightAddr (s : Arm64.State) := s.readReg64 .x1
def scratchRegion (s : Arm64.State) : Region := ⟨scratch s, 64⟩
def mulScope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (imageRegion base).Contains p ∨
    (((fieldRegion (leftAddr s)).Contains p ∨ (fieldRegion (rightAddr s)).Contains p) ∧
      ¬(fieldRegion (resultAddr s)).Contains p)
  exclusive p := (fieldRegion (resultAddr s)).Contains p ∨ (scratchRegion s).Contains p

structure Invocation (base : Address) where
  cpu : Arm64.State
  fpcr : BitVec 32
  pc : cpu.pc = base
  alignedCode : base.toNat % 4 = 0
  live : cpu.status = .Running
  code : (image base).CodeLoaded cpu.mem
  codeExtent : (imageRegion base).Valid
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  stackExtent : (scratchRegion cpu).Valid
  stackLeftDisjoint : (scratchRegion cpu).Disjoint (fieldRegion (leftAddr cpu))
  stackRightDisjoint : (scratchRegion cpu).Disjoint (fieldRegion (rightAddr cpu))
  resultLeftDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  resultRightDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))
  stackResultDisjoint : (scratchRegion cpu).Disjoint (fieldRegion (resultAddr cpu))
  stackCodeDisjoint : (scratchRegion cpu).Disjoint (imageRegion base)
  codeDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (imageRegion base)
  alignedResult : (resultAddr cpu).toNat % 8 = 0
  alignedLeft : (leftAddr cpu).toNat % 8 = 0
  alignedRight : (rightAddr cpu).toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readLeft : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readRight : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeResult : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
private noncomputable def Invocation.clipped {base : Address} (c : Invocation base) : Invocation base := by
  let sc := mulScope base c.cpu
  refine { c with
    cpu := view sc c.cpu
    code := ?_
    readLeft := ?_
    readRight := ?_
    readStack := ?_
    writeStack := ?_
    writeResult := ?_ }
  · rw [view_mem]
    apply code_view c.code
    intro i hi
    have length : (image base).code.length = 592 := by change (image 0).code.length = 592; decide +kernel
    apply Or.inl; apply Or.inl
    exact caller_region_contains_offset _ c.codeExtent _ (by simpa only [length] using hi)
  · intro p hp
    exact restrict_byte_read (.inl (.inr ⟨.inl hp, fun h => c.resultLeftDisjoint p ⟨h, hp⟩⟩))
      (c.readLeft p hp)
  · intro p hp
    exact restrict_byte_read (.inl (.inr ⟨.inr hp, fun h => c.resultRightDisjoint p ⟨h, hp⟩⟩))
      (c.readRight p hp)
  · intro p hp
    exact restrict_byte_read (.inr (.inr hp)) (c.readStack p hp)
  · intro p hp
    exact restrict_byte_write (.inr hp) (c.writeStack p hp)
  · intro p hp
    exact restrict_byte_write (.inl hp) (c.writeResult p hp)

private theorem Invocation.clippedRights {base : Address} (c : Invocation base) :
    ScopedPermissions (mulScope base c.cpu) c.clipped.cpu.mem :=
  Crypto.BlsFp12Mul.ARM64.view_scoped _ _

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (mulScope base c.cpu) (fun _ => True)

private theorem nth_inside (i : Fin 4) : i.val * 8 + 8 ≤ 32 := by
  have := i.isLt
  omega

private theorem Invocation.operands {base : Address} (c : Invocation base) : Operands c.cpu :=
  ⟨fun i => caller_region_read _ _ c.leftExtent c.readLeft _ _ (nth_inside i),
   fun i => caller_region_read _ _ c.rightExtent c.readRight _ _ (nth_inside i),
   fun i => caller_region_write _ _ c.resultExtent c.writeResult _ _ (nth_inside i)⟩

private theorem stack_inside (i : Fin 8) : i.val * 8 + 8 ≤ 64 := by
  have := i.isLt
  omega

private theorem Invocation.stack (c : Invocation base) :
    StackRead c.cpu.mem (scratch c.cpu) ∧ StackWrite c.cpu.mem (scratch c.cpu) :=
  ⟨fun i => caller_region_read _ _ c.stackExtent c.readStack _ _ (stack_inside i),
   fun i => caller_region_write _ _ c.stackExtent c.writeStack _ _ (stack_inside i)⟩

def nthWord (w : Words) (i : Nat) : Word :=
  match i with
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

private theorem stores_as_words (m : Arm64.Memory) (p : Address) (w : Words) :
    storeWords m p w = writeWords m p (nthWord w) 4 := by
  simp [storeWords, writeWords, nthWord]

private theorem resultByteHeld {base : Address} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (mulScope base c.cpu).protected (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  apply Or.inl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

structure Result {base : Address} (c : Invocation base) (out : Arm64.State) : Prop where
  exactWords : readWords out.mem (resultAddr c.cpu) = resultWords c.cpu
  fieldValue : Crypto.X25519.Mul.Standard.fieldValue (readWords out.mem (resultAddr c.cpu)).bytes =
    Crypto.X25519.Mul.Standard.fieldValue (inputLeft c.cpu).bytes * Crypto.X25519.Mul.Standard.fieldValue (inputRight c.cpu).bytes
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  success : out.readReg64 .x0 = 0
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (mulScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    ¬(scratchRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  permissions : ∀ p, (mulScope base c.cpu).protected p → out.mem.perm p = c.cpu.mem.perm p

private theorem native_permissions {img : Arm64.Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick start trace out}
    (run : ScheduledExecution img env tick start trace out) :
    ∀ p, borrow.protected p → out.mem.perm p = start.mem.perm p := by
  induction run with
  | nil => exact fun _ _ => rfl
  | @step tick s out i rest allowed running fetched global safe tail ih =>
    intro p held
    have keeps := env.cells tick s trivial p held
    exact (ih p held).trans ((local_permissions i allowed (env.advance tick s) p).trans
      (by simp only [Arm64.Memory.perm, keeps]))

def run (s : Arm64.State) := runDecoded program s

attribute [local irreducible] run

set_option maxRecDepth 16384 in
private theorem scheduleSerial {base : Address} (c : Invocation base) (env : c.Environment)
    {serialState : Arm64.State} {events : List InstructionObservation}
    (path : Replay (image base) c.cpu program events serialState)
    (facts : SerialResult c.cpu serialState)
    (regsSaved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu serialState) :
    ∃ out, ScheduledExecution (image base) env 0 c.cpu events out ∧
      events.length ≤ 148 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (mulScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨memory, stack, ret, running, success⟩ := facts
  have straightLine := checkStraightLine_permitted image_decodes
  let small := c.clipped
  obtain ⟨smallEvents, smallPath⟩ := native_trace small.pc small.live small.code
    small.operands small.alignedStack small.stack
  have same : PublicRegisters publicArgs small.cpu c.cpu := ⟨rfl, rfl, fun _ _ => rfl⟩
  have trace := public_trace smallPath path same
  have owned : ∀ e ∈ events, CallAccess (mulScope base c.cpu) (observedAccessEvent e) := by
    rw [← trace]
    exact smallPath.borrowed_accesses straightLine c.clippedRights
  obtain ⟨out, scheduled, states, cells⟩ := Crypto.Ed25519.FeMul.ARM64.scheduled_owned path straightLine env owned
    0 c.cpu rfl (fun _ _ => rfl)
  have word (i : Fin 4) : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (resultWords c.cpu) i.val := by
    have agree : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
      read64_eq_of_cells _ (fun j => (cells _ (resultByteHeld c i j)).symm)
    rw [agree, memory, stores_as_words]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have output : readWords out.mem (resultAddr c.cpu) = resultWords c.cpu := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    generalize resultWords c.cpu = w at h0 h1 h2 h3 ⊢
    cases w
    simp [readWords, nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨out, scheduled, by rw [path.event_count]; decide +kernel, ?_,
    owned⟩
  refine ⟨output, by rw [output]; exact (representsProduct_iff_fieldValue _ _ _).mp (result_reference c.cpu), (congrArg Arm64.State.pc states).symm.trans ret,
    (congrArg Arm64.State.status states).symm.trans (running.trans c.live),
    by simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 .x0) states).symm.trans success,
    ?_, ?_, native_permissions scheduled⟩
  · refine ⟨?_, (congrArg Arm64.State.sp states).symm.trans stack,
      (congrArg Arm64.State.vregs states).symm.trans regsSaved.vectors,
      (congrArg Arm64.State.fpsr states).symm.trans regsSaved.fpsr,
      (congrArg Arm64.State.tpidrEl0 states).symm.trans regsSaved.threadPointer⟩
    funext i
    have agree (r : Arm64.Reg) : out.readReg64 r = serialState.readReg64 r := by
      simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) states).symm
    unfold nonvolatile
    exact (agree _).trans (regsSaved.regs _ (by simp [nativeSaved, BitVec.toNat_ofNat]; omega))
  · intro p held outside outsideStack
    exact (cells p held).symm.trans (by
      rw [memory, stores_as_words]
      refine (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultExtent p outside)).trans ?_
      exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.stackExtent p outsideStack))

set_option maxRecDepth 16384 in
private theorem scheduledMul {base : Address} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay (image base) c.cpu program events (run c.cpu) ∧
      ScheduledExecution (image base) env 0 c.cpu events out ∧
      events.length ≤ 148 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (mulScope base c.cpu) (observedAccessEvent e) := by
  have native : ∃ events, Replay (image base) c.cpu program events (run c.cpu) := by
    simpa only [run] using native_trace c.pc c.live c.code c.operands c.alignedStack c.stack
  have regsSaved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu (run c.cpu) := by
    simpa only [run] using frame c.cpu
  obtain ⟨events, path⟩ := native
  have facts : SerialResult c.cpu (run c.cpu) := by
    simpa only [run] using serial_effect c.cpu c.operands c.alignedStack c.stack
  obtain ⟨out, scheduled, bound, result, accesses⟩ := scheduleSerial c env path facts regsSaved
  exact ⟨out, events, path, scheduled, bound, result, accesses⟩

abbrev FullState := Crypto.ARM64.CallFrame.State

/-- The upstream scalar decoder supplies the CPU step. The ordinary integer
instructions leave the extended FPCR state alone at every scheduled step. -/
inductive FramedExecution (img : Arm64.Program) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → FullState → List InstructionObservation → FullState → Prop where
  | nil (tick before) : FramedExecution img env tick before [] before
  | step {tick : Nat} {before out : FullState} {op : Arm64.Instr} {rest}
      (allowed : localInstruction op = true)
      (running : (env.advance tick before.cpu).status = .Running)
      (fetched : img.fetchMem (env.advance tick before.cpu).mem (env.advance tick before.cpu).pc = some op)
      (global : GlobalTail (Crypto.ChaCha20.ARM64.execute op (env.advance tick before.cpu)) =
        GlobalTail (env.advance tick before.cpu))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick before.cpu)))
        (env.event tick before.cpu))
      (later : FramedExecution img env (tick + 1)
        ⟨Crypto.ChaCha20.ARM64.execute op (env.advance tick before.cpu), before.fpcr⟩ rest out) :
      FramedExecution img env tick before (instructionObservation op (env.advance tick before.cpu) :: rest) out

theorem FramedExecution.fpcr_preserved {img : Arm64.Program} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick before events out}
    (run : FramedExecution img env tick before events out) : out.fpcr = before.fpcr := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact ih

private theorem FramedExecution.lift {img : Arm64.Program} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick before events out}
    (run : ScheduledExecution img env tick before events out) (fpcr : BitVec 32) :
    FramedExecution img env tick ⟨before, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih => exact .step allowed running fetched global safe ih

def specification : BorrowedNative where
  State := FullState
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Crypto.AES128CTR.ARM64.TimingProfile
  scope := fun {base} c => mulScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result := fun c out => Result c out.cpu ∧ out.fpcr = c.fpcr
  stepBound := fun _ => 148
  scheduled := fun {base} c env events out => FramedExecution (image base) env 0 ⟨c.cpu, c.fpcr⟩ events out
  costed := fun {base} c env profile events out cost =>
    FramedExecution (image base) env 0 ⟨c.cpu, c.fpcr⟩ events out ∧ cost = profile.traceCost events
  samePublic a b := PublicRegisters publicArgs a.cpu b.cpu

namespace x25519_mul

def requirements : BorrowedState.Requirements :=
  ⟨specification, fun out => out.cpu.readReg64 .x0, fun _ => 0⟩

set_option maxRecDepth 16384 in
theorem equal : BorrowedState.Equal requirements := by
  refine ⟨specification.equal ?_ ?_ (fun _ => instructionUnits) ?_, fun _ _ r => r.1.success⟩
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledMul call env
    exact ⟨⟨out, call.fpcr⟩, events, FramedExecution.lift native _, bound, ⟨result, rfl⟩,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledMul a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledMul b envB
    have observed := public_trace runA runB same
    rw [← observed] at scheduledB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, eventsA, profile.traceCost eventsA,
      ⟨FramedExecution.lift scheduledA _, rfl⟩, ⟨FramedExecution.lift scheduledB _, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

end x25519_mul

end Crypto.X25519.Mul.Standard.ARM64
