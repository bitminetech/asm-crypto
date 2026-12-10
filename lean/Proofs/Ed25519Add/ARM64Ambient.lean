import Proofs.Ed25519Add.ARM64Equal
import Proofs.Ed25519FeMul.ARM64AmbientSchedule
import Reference.Ed25519AddRFC
import Proofs.X25519Add.Borrow
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Add.ARM64.Standard

open Crypto.Ed25519.Add.ARM64
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Word Words Words.bytes fieldRegion scope)
open Crypto.X25519.Add (addLastCarry38 addCarry38 addLimbs)
open Crypto.X25519.Add (RepresentsSum)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved)

def imageRegion (base : Address) : Region := ⟨base, 84⟩
def resultAddr (s : Arm64.State) := s.readReg64 .x2
def leftAddr (s : Arm64.State) := s.readReg64 .x0
def rightAddr (s : Arm64.State) := s.readReg64 .x1
def addScope (base : Address) (s : Arm64.State) : BorrowScope :=
  scope (resultAddr s) (leftAddr s) (rightAddr s) (imageRegion base).Contains

structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : (image base).CodeLoaded cpu.mem
  codeExtent : (imageRegion base).Valid
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  leftDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  rightDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))
  codeDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (imageRegion base)
  alignedResult : (resultAddr cpu).toNat % 8 = 0
  alignedLeft : (leftAddr cpu).toNat % 8 = 0
  alignedRight : (rightAddr cpu).toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readLeft : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readRight : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (addScope base c.cpu) (fun _ => True)

private theorem nth_inside (i : Fin 4) : i.val * 8 + 8 ≤ 32 := by
  have := i.isLt
  omega

private theorem Invocation.operands {base : Address} (c : Invocation base) : Operands c.cpu :=
  ⟨fun i => caller_region_read _ _ c.leftExtent c.readLeft _ _ (nth_inside i),
   fun i => caller_region_read _ _ c.rightExtent c.readRight _ _ (nth_inside i),
   fun i => caller_region_write _ _ c.resultExtent c.writeResult _ _ (nth_inside i)⟩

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
    (addScope base c.cpu).protected (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

private theorem exact_arithmetic (a b : Words) :
    (Crypto.X25519.Add.addLastCarry38 (Crypto.X25519.Add.addCarry38
      (Crypto.X25519.Add.addLimbs a b))).value =
      Crypto.X25519.Add.foldCarry (Crypto.X25519.Add.foldCarry (a.value + b.value)) := by
  have bound : Crypto.X25519.Add.packed (Crypto.X25519.Add.addCarry38
      (Crypto.X25519.Add.addLimbs a b)) < Crypto.X25519.Add.wordBound + 38 := by
    rw [Crypto.X25519.Add.packed_fold, Crypto.X25519.Add.packed_sum]
    apply Crypto.X25519.Add.first_fold_bound
    have ha := a.value_lt
    have hb := b.value_lt
    change a.value < Crypto.X25519.Add.wordBound at ha
    change b.value < Crypto.X25519.Add.wordBound at hb
    omega
  rw [Crypto.X25519.Add.last_fold_value _ bound, Crypto.X25519.Add.packed_fold,
    Crypto.X25519.Add.packed_sum]

def inputs (s : Arm64.State) : Words × Words :=
  (readWords s.mem (leftAddr s), readWords s.mem (rightAddr s))

def answer (s : Arm64.State) : Words :=
  addLastCarry38 (addCarry38 (addLimbs (inputs s).1 (inputs s).2))

structure Result {base : Address} (c : Invocation base) (out : Arm64.State) : Prop where
  exactWords : readWords out.mem (resultAddr c.cpu) = answer c.cpu
  exactRepresentative : EthLib.Base.ByteOrder.ofLE (readWords out.mem (resultAddr c.cpu)).bytes =
    Crypto.X25519.Add.foldCarry (Crypto.X25519.Add.foldCarry
      (EthLib.Base.ByteOrder.ofLE (inputs c.cpu).1.bytes + EthLib.Base.ByteOrder.ofLE (inputs c.cpu).2.bytes))
  fieldValue : EthLib.Base.ByteOrder.ofLE (readWords out.mem (resultAddr c.cpu)).bytes % Crypto.Ed25519.Add.rfcPrime =
    Crypto.Ed25519.Add.rfcSum (inputs c.cpu).1.bytes (inputs c.cpu).2.bytes
  status : out.readReg64 .x0 = 0
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (addScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

def run (s : Arm64.State) := runDecoded program s

attribute [local irreducible] run

noncomputable def clipped {base : Address} (c : Invocation base) : Crypto.Ed25519.Add.ARM64.Invocation base := by
  let sc := addScope base c.cpu
  have eqScope : addScope base (view sc c.cpu) = sc := by
    simp [sc, addScope, resultAddr, leftAddr, rightAddr]
  refine { cpu := view sc c.cpu
           pc := by simpa [resultAddr, leftAddr, rightAddr, Arm64.State.spAligned] using c.pc
           live := by simpa [resultAddr, leftAddr, rightAddr, Arm64.State.spAligned] using c.live
           codeExtent := c.codeExtent
           resultExtent := by simpa [resultAddr, leftAddr, rightAddr] using c.resultExtent
           leftExtent := by simpa [resultAddr, leftAddr, rightAddr] using c.leftExtent
           rightExtent := by simpa [resultAddr, leftAddr, rightAddr] using c.rightExtent
           leftDisjoint := by simpa [resultAddr, leftAddr, rightAddr] using c.leftDisjoint
           rightDisjoint := by simpa [resultAddr, leftAddr, rightAddr] using c.rightDisjoint
           codeDisjoint := by simpa [resultAddr, leftAddr, rightAddr] using c.codeDisjoint
           alignedResult := by simpa [resultAddr, leftAddr, rightAddr] using c.alignedResult
           alignedLeft := by simpa [resultAddr, leftAddr, rightAddr] using c.alignedLeft
           alignedRight := by simpa [resultAddr, leftAddr, rightAddr] using c.alignedRight
           alignedStack := by simpa [Arm64.State.spAligned] using c.alignedStack
           alignedReturn := by simpa using c.alignedReturn
           code := ?_, readLeft := ?_, readRight := ?_, writeResult := ?_, permissions := ?_ }
  · rw [view_mem]
    apply code_view c.code
    intro i hi
    apply Or.inl; apply Or.inl
    apply caller_region_contains_offset _ c.codeExtent
    have length : (image base).code.length = 84 := by change (image 0).code.length = 84; decide +kernel
    simpa [image, Crypto.Poly1305.ARM64.routineImage] using (show i < 84 by omega)
  · intro p hp
    rw [view_mem]
    apply restrict_byte_read _ (c.readLeft p hp)
    exact Or.inl (Or.inr ⟨Or.inl hp, fun h => c.leftDisjoint p ⟨h, hp⟩⟩)
  · intro p hp
    rw [view_mem]
    apply restrict_byte_read _ (c.readRight p hp)
    exact Or.inl (Or.inr ⟨Or.inr hp, fun h => c.rightDisjoint p ⟨h, hp⟩⟩)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write hp (c.writeResult p hp)
  · change ScopedPermissions (addScope base (view sc c.cpu)) (view sc c.cpu).mem
    rw [eqScope, view_mem]
    exact view_scoped sc c.cpu.mem

set_option maxRecDepth 8192 in
private theorem scheduledAdd {base : Address} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay (image base) c.cpu program events (run c.cpu) ∧
      ScheduledExecution (image base) env 0 c.cpu events out ∧
      events.length ≤ 21 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (addScope base c.cpu) (observedAccessEvent e) := by
  have facts : (run c.cpu).mem = storeWords c.cpu.mem (resultAddr c.cpu) (answer c.cpu) ∧
      (run c.cpu).pc = c.cpu.readReg64 .lr ∧ (run c.cpu).sp = c.cpu.sp ∧
      (run c.cpu).status = c.cpu.status ∧ (run c.cpu).readReg64 .x0 = 0 ∧
      RepresentsSum (inputs c.cpu).1.bytes (inputs c.cpu).2.bytes (answer c.cpu).bytes := by
    simpa only [run, resultAddr, leftAddr, rightAddr, inputs, answer] using serial c.cpu c.operands
  have saved := frame c.cpu
  have native : ∃ events, Replay (image base) c.cpu program events (run c.cpu) := by
    simpa only [run] using native_trace c.pc c.live c.code c.operands
  have regsSaved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu (run c.cpu) := by
    simpa only [run] using saved
  generalize run c.cpu = serialState at native facts regsSaved ⊢
  obtain ⟨events, path⟩ := native
  obtain ⟨memory, ret, stack, running, zero, reference⟩ := facts
  have straightLine := checkStraightLine_permitted image_decodes
  let small := clipped c
  have smallOperands : Operands small.cpu :=
    ⟨fun i => caller_region_read _ _ small.leftExtent small.readLeft _ _ (nth_inside i),
     fun i => caller_region_read _ _ small.rightExtent small.readRight _ _ (nth_inside i),
     fun i => caller_region_write _ _ small.resultExtent small.writeResult _ _ (nth_inside i)⟩
  obtain ⟨smallEvents, smallPath⟩ := native_trace small.pc small.live small.code smallOperands
  have same : PublicRegisters [0#5, 1#5, 2#5, 30#5] small.cpu c.cpu := by
    exact ⟨rfl, rfl, fun r hr => view_reg _ _ _⟩
  have trace := public_trace smallPath path same
  have held := smallPath.borrowed_accesses straightLine small.permissions
  have owned : ∀ e ∈ events, CallAccess (addScope base c.cpu) (observedAccessEvent e) := by
    rw [← trace]
    simpa [small, clipped, addScope, resultAddr, leftAddr, rightAddr] using held
  obtain ⟨out, scheduled, states, cells⟩ := Crypto.Ed25519.FeMul.ARM64.scheduled_owned path straightLine env owned 0 c.cpu rfl
    (fun _ _ => rfl)
  have word (i : Fin 4) : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer c.cpu) i.val := by
    have agree : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
      read64_eq_of_cells _ (fun j => (cells _ (resultByteHeld c i j)).symm)
    rw [agree, memory, stores_as_words, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have output : readWords out.mem (resultAddr c.cpu) = answer c.cpu := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    generalize answer c.cpu = w at h0 h1 h2 h3 ⊢
    cases w
    simp [readWords, nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨out, events, path, scheduled, by rw [path.event_count]; decide +kernel, ?_,
    owned⟩
  refine ⟨output, ?_, ?_, ?_, (congrArg Arm64.State.pc states).symm.trans ret,
    (congrArg Arm64.State.status states).symm.trans (running.trans c.live), ?_, ?_⟩
  · rw [output, Crypto.X25519.Add.ofLE_words, Crypto.X25519.Add.ofLE_words,
      Crypto.X25519.Add.ofLE_words]
    exact exact_arithmetic _ _
  · rw [output]
    exact reference
  · simpa only [projection_read64] using ((congrArg (fun s : Arm64.State => s.readReg64 .x0) states).symm.trans zero)
  · refine ⟨?_, (congrArg Arm64.State.sp states).symm.trans stack,
      (congrArg Arm64.State.vregs states).symm.trans regsSaved.vectors,
      (congrArg Arm64.State.fpsr states).symm.trans regsSaved.fpsr,
      (congrArg Arm64.State.tpidrEl0 states).symm.trans regsSaved.threadPointer⟩
    funext i
    have agree (r : Arm64.Reg) : out.readReg64 r = serialState.readReg64 r := by
      simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) states).symm
    unfold nonvolatile
    exact (agree _).trans (regsSaved.regs _ (by simp [nativeSaved, BitVec.toNat_ofNat]; omega))
  · intro p held outside
    exact (cells p held).symm.trans (by
      rw [memory, stores_as_words]
      apply writeWords_outside
      exact caller_outside_delta _ c.resultExtent p outside)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => addScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 21
  scheduled := fun {base} c env events out => ScheduledExecution (image base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution (image base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters [0#5, 1#5, 2#5, 30#5] a.cpu b.cpu

namespace ed25519_fe_add

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledAdd call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledAdd a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledAdd b envB
    have observed := public_trace runA runB same
    rw [← observed] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

end ed25519_fe_add

end Crypto.Ed25519.Add.ARM64.Standard
