import Proofs.Ed25519FeMul.ARM64AmbientSchedule
import Proofs.Ed25519FeMul.ARM64Result
import Proofs.X25519Add.Borrow
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.FeMul.ARM64.Standard

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Word Words Words.bytes fieldRegion scope)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.BlsFp12Mul.ARM64 (view view_pc view_live view_sp view_reg view_mem view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.X25519.Mul.ARM64 (scratch stackImage resultWords StackRead StackWrite)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved)

structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : (image base).CodeLoaded cpu.mem
  codeExtent : (imageRegion base).Valid
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  stackExtent : (scratchRegion cpu).Valid
  stackLeftDisjoint : (scratchRegion cpu).Disjoint (fieldRegion (leftAddr cpu))
  stackRightDisjoint : (scratchRegion cpu).Disjoint (fieldRegion (rightAddr cpu))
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
  separateLeft : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  separateRight : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (mulScope base c.cpu) (fun _ => True)

private theorem nth_inside (i : Fin 4) : i.val * 8 + 8 ≤ 32 := by
  have := i.isLt
  omega

private theorem Invocation.operands {base : Address} (c : Invocation base) :
    Crypto.X25519.Add.ARM64.Operands (runDecoded argumentPermutation c.cpu) := by
  obtain ⟨mem, sp, status, out, left, right, lr⟩ := permutation_facts c.cpu
  refine ⟨?_, ?_, ?_⟩
  · intro i; rw [mem, left]; exact caller_region_read _ _ c.leftExtent c.readLeft _ _ (nth_inside i)
  · intro i; rw [mem, right]; exact caller_region_read _ _ c.rightExtent c.readRight _ _ (nth_inside i)
  · intro i; rw [mem, out]; exact caller_region_write _ _ c.resultExtent c.writeResult _ _ (nth_inside i)

private theorem stack_inside (i : Fin 8) : i.val * 8 + 8 ≤ 64 := by
  have := i.isLt
  omega

private theorem Invocation.stack (c : Invocation base) :
    StackRead (runDecoded argumentPermutation c.cpu).mem (scratch (runDecoded argumentPermutation c.cpu)) ∧
    StackWrite (runDecoded argumentPermutation c.cpu).mem (scratch (runDecoded argumentPermutation c.cpu)) := by
  obtain ⟨mem, sp, status, out, left, right, lr⟩ := permutation_facts c.cpu
  simp only [scratch, sp, mem]
  exact ⟨fun i => caller_region_read _ _ c.stackExtent c.readStack _ _ (stack_inside i),
   fun i => caller_region_write _ _ c.stackExtent c.writeStack _ _ (stack_inside i)⟩

private theorem Invocation.aligned (c : Invocation base) : (runDecoded argumentPermutation c.cpu).spAligned = true := by
  obtain ⟨mem, sp, status, out, left, right, lr⟩ := permutation_facts c.cpu
  simpa [Arm64.State.spAligned, sp] using c.alignedStack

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
  exactBytes : (readWords out.mem (resultAddr c.cpu)).bytes = reference (readWords c.cpu.mem (leftAddr c.cpu)).bytes (readWords c.cpu.mem (rightAddr c.cpu)).bytes
  rfcResidue : EthLib.Base.ByteOrder.ofLE (readWords out.mem (resultAddr c.cpu)).bytes % rfcPrime = rfcProduct (readWords c.cpu.mem (leftAddr c.cpu)).bytes (readWords c.cpu.mem (rightAddr c.cpu)).bytes
  status : out.readReg64 .x0 = 0
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (mulScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    ¬(scratchRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def run (s : Arm64.State) := runDecoded program s

attribute [local irreducible] run

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem scheduleSerial {base : Address} (c : Invocation base) (env : c.Environment)
    {serialState : Arm64.State} {events : List InstructionObservation}
    (path : Replay (image base) c.cpu program events serialState)
    (serial : serialState = runDecoded program c.cpu)
    (owned : ∀ e ∈ events, CallAccess (mulScope base c.cpu) (observedAccessEvent e)) :
    ∃ out, ScheduledExecution (image base) env 0 c.cpu events out ∧
      events.length ≤ 152 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (mulScope base c.cpu) (observedAccessEvent e) := by
  have straightLine := checkStraightLine_permitted image_decodes
  obtain ⟨out, scheduled, states, cells⟩ := scheduled_owned path straightLine env owned 0 c.cpu rfl
    (fun _ _ => rfl)
  have word (i : Fin 4) : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      serialState.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
    read64_eq_of_cells _ (fun j => (cells _ (resultByteHeld c i j)).symm)
  have output : readWords out.mem (resultAddr c.cpu) = readWords serialState.mem (resultAddr c.cpu) := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    simp [readWords] at h0 h1 h2 h3 ⊢
    exact ⟨h0, h1, h2, h3⟩
  have facts := serial_result c.cpu c.operands c.aligned c.stack
  have exactOutput := output_exact c.cpu c.operands c.aligned c.stack
  rw [← serial] at facts exactOutput
  obtain ⟨memory, stack, ret, running, status, bytes⟩ := facts
  obtain ⟨exactBytes, residue, _⟩ := exactOutput
  have regsSaved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu serialState := by
    rw [serial]; exact frame c.cpu
  refine ⟨out, scheduled, by rw [path.event_count]; decide +kernel, ?_,
    owned⟩
  refine ⟨?_, ?_, ?_, (congrArg Arm64.State.pc states).symm.trans ret,
    (congrArg Arm64.State.status states).symm.trans (running.trans c.live), ?_, ?_⟩
  · rw [output]; exact exactBytes
  · rw [output]; exact residue
  · have agree := congrArg (fun s : Arm64.State => s.readReg64 .x0) states
    have same : out.readReg64 .x0 = serialState.readReg64 .x0 := by simpa only [projection_read64] using agree.symm
    exact same.trans status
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
    refine (cells p held).symm.trans ?_
    rw [memory, stores_as_words]
    obtain ⟨m, sp, st, out, left, right, lr⟩ := permutation_facts c.cpu
    simp only [stackImage, scratch, sp, m]
    exact (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultExtent p outside)).trans
      (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.stackExtent p outsideStack))

noncomputable def clipped {base : Address} (c : Invocation base) : Crypto.Ed25519.FeMul.ARM64.Invocation base := by
  let sc := mulScope base c.cpu
  have eqScope : mulScope base (view sc c.cpu) = sc := by
    simp [sc, mulScope, resultAddr, leftAddr, rightAddr, scratchRegion, scratch]
  refine { cpu := view sc c.cpu
           pc := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.pc
           live := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.live
           codeExtent := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.codeExtent
           resultExtent := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.resultExtent
           leftExtent := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.leftExtent
           rightExtent := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.rightExtent
           stackExtent := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.stackExtent
           stackLeftDisjoint := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.stackLeftDisjoint
           stackRightDisjoint := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.stackRightDisjoint
           stackResultDisjoint := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.stackResultDisjoint
           stackCodeDisjoint := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.stackCodeDisjoint
           codeDisjoint := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.codeDisjoint
           alignedResult := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.alignedResult
           alignedLeft := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.alignedLeft
           alignedRight := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.alignedRight
           alignedStack := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.alignedStack
           alignedReturn := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.alignedReturn
           separateLeft := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.separateLeft
           separateRight := by simpa [resultAddr, leftAddr, rightAddr, scratchRegion, scratch, Arm64.State.spAligned] using c.separateRight
           code := ?_
           readLeft := ?_
           readRight := ?_
           readStack := ?_
           writeStack := ?_
           writeResult := ?_
           permissions := ?_ }
  · rw [view_mem]
    apply code_view c.code
    intro i hi
    apply Or.inl; apply Or.inl
    apply caller_region_contains_offset _ c.codeExtent
    have length : (image base).code.length = 608 := by change (image 0).code.length = 608; decide +kernel
    simpa [image, Crypto.Poly1305.ARM64.routineImage] using (show i < 608 by omega)
  · intro p hp
    rw [view_mem]
    apply restrict_byte_read _ (c.readLeft p hp)
    exact Or.inl (Or.inr ⟨Or.inl hp, fun h => c.separateLeft p ⟨h, hp⟩⟩)
  · intro p hp
    rw [view_mem]
    apply restrict_byte_read _ (c.readRight p hp)
    exact Or.inl (Or.inr ⟨Or.inr hp, fun h => c.separateRight p ⟨h, hp⟩⟩)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (Or.inr (Or.inr hp)) (c.readStack p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write (Or.inr hp) (c.writeStack p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write (Or.inl hp) (c.writeResult p hp)
  · rw [eqScope, view_mem]
    exact view_scoped sc c.cpu.mem

set_option maxRecDepth 32768 in
private theorem scheduledMul {base : Address} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay (image base) c.cpu program events (run c.cpu) ∧
      ScheduledExecution (image base) env 0 c.cpu events out ∧
      events.length ≤ 152 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (mulScope base c.cpu) (observedAccessEvent e) := by
  let small := clipped c
  obtain ⟨smallEvents, smallPath⟩ := native_trace small.pc small.live small.code small.operands small.aligned small.stack
  obtain ⟨events, path⟩ := native_trace c.pc c.live c.code c.operands c.aligned c.stack
  have same : PublicRegisters initialArgs small.cpu c.cpu := by
    exact ⟨rfl, rfl, fun r hr => view_reg _ _ _⟩
  have trace := public_trace smallPath path same
  have held := smallPath.borrowed_accesses (checkStraightLine_permitted image_decodes) small.permissions
  have owned : ∀ e ∈ events, CallAccess (mulScope base c.cpu) (observedAccessEvent e) := by
    rw [← trace]
    simpa [small, clipped, mulScope, resultAddr, leftAddr, rightAddr, scratchRegion, scratch] using held
  obtain ⟨out, scheduled, bound, result, accesses⟩ := scheduleSerial c env path rfl owned
  exact ⟨out, events, by simpa only [run] using path, scheduled, bound, result, accesses⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => mulScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 152
  scheduled := fun {base} c env events out => ScheduledExecution (image base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution (image base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters initialArgs a.cpu b.cpu

namespace ed25519_fe_mul

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 16384 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledMul call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledMul a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledMul b envB
    have observed := public_trace runA runB same
    rw [← observed] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

end ed25519_fe_mul

end Crypto.Ed25519.FeMul.ARM64.Standard
