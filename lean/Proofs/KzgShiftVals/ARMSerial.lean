import Proofs.KzgShiftVals.ARMPlatform
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)

structure Invocation.Environment {base : Word} (c : Invocation base) where
  memory : BorrowEnvironment (scope base c.cpu c.n) (fun _ => True)
  fpcr : BitVec 32

def scheduled {base : Word} (c : Invocation base) (env : c.Environment)
    (trace : List InstructionObservation) (out : State) : Prop :=
  FramedSchedule (imageAt base) env.memory modelStep (modelEnvironment env.memory) 0
    ⟨c.cpu, env.fpcr⟩ trace ⟨out, env.fpcr⟩

def instructionBound (n : Nat) : Nat := 459 * n + 29

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  values : ∀ i < c.n, (readLimbs out.mem (scalarArea c i).base).value = expectedResidue c i
  pc : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  zero : out.readReg64 .x0 = 0
  live : out.status = .Running
  frame : ∀ p, (scope base c.cpu c.n).protected p → ¬(scope base c.cpu c.n).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem serial {base : Word} (c : Invocation base) :
    ∃ trace out, trace.length = instructionBound c.n ∧
      LinkedExecution (imageAt base) c.cpu trace out ∧ Result c out := by
  obtain ⟨head, headSize, entered, first⟩ := starting_loop c
  obtain ⟨body, stop, loopSize, iterations, final⟩ := run_loop first
  obtain ⟨tail, ret⟩ := finish_linked final
  have path := (entered.append iterations).append ret.path
  refine ⟨_, returned stop, ?_, path, ⟨?_, ret.pc, complete_abi c path ret, ret.zero, ret.live, ?_⟩⟩
  · simp only [List.length_append, headSize, loopSize, Nat.sub_zero, ret.cost, instructionBound]
    omega
  · rw [ret.memory]
    exact final.valuesDone
  · intro p _ outside
    rw [ret.memory]
    exact final.memory.untouched p outside

theorem realize {base : Word} (c : Invocation base) (env : c.Environment)
    {trace : List InstructionObservation} {out : State}
    (path : LinkedExecution (imageAt base) c.cpu trace out) (result : Result c out)
    (owned : ∀ e ∈ trace, CallAccess (scope base c.cpu c.n) (observedAccessEvent e)) :
    ∃ actual, scheduled c env trace actual ∧ Result c actual ∧
      ∀ e ∈ trace, CallAccess (scope base c.cpu c.n) (observedAccessEvent e) := by
  obtain ⟨actual, run, cpu, memory⟩ := path.scheduled_owned env.memory owned 0 c.cpu rfl (fun _ _ => rfl)
  have abi := modeled_abi_of_projection c.cpu c.cpu out actual rfl cpu result.abi
  refine ⟨actual, lift_schedule run env.fpcr,
    ⟨?_, (congrArg State.pc cpu).symm.trans result.pc, abi, ?_,
      (congrArg State.status cpu).symm.trans result.live, ?_⟩, owned⟩
  · intro i fit
    have agree := read_unchanged (scalar_valid c fit) (by change 32 ≤ 32; decide)
      (fun p inside => (memory p (.inr (.inr (scalar_inside c fit p inside)))).symm)
    exact (congrArg Crypto.P256.ModAdd.Words.value agree).trans (result.values i fit)
  · have equal := congrArg (fun t : State => t.readReg64 .x0) cpu
    exact (by simpa only [projection_read64] using equal.symm : actual.readReg64 .x0 = out.readReg64 .x0).trans result.zero
  · intro p held outside
    exact (memory p held).symm.trans (result.frame p held outside)

private theorem same_code_size (bytes : List (Array UInt8)) (address : Word) :
    (Crypto.Poly1305.ARM64.routineImage bytes address).code.length =
    (Crypto.Poly1305.ARM64.routineImage bytes 0#64).code.length := rfl

private theorem routine_base (bytes : List (Array UInt8)) (address : Word) :
    (Crypto.Poly1305.ARM64.routineImage bytes address).base = address := rfl

private theorem code_covers (base : Word) (tag : Image) :
    ∃ r ∈ fixedRegions base, r.base = (imageAt base tag).base ∧
      r.bytes = (imageAt base tag).code.length := by
  cases tag
  · refine ⟨⟨base, 192⟩, List.mem_cons_self, (routine_base arm64Instructions base).symm, ?_⟩
    exact (same_code_size arm64Instructions base |>.trans wrapper_size).symm
  · refine ⟨Crypto.Kzg.FrMul.ARM64.programRegion (multiplyBase base),
      List.mem_cons_of_mem _ List.mem_cons_self,
      (routine_base Crypto.Kzg.FrMul.arm64Instructions (multiplyBase base)).symm, ?_⟩
    exact (same_code_size Crypto.Kzg.FrMul.arm64Instructions (multiplyBase base) |>.trans product_size).symm

private theorem readLimbs_view (sc : BorrowScope) (s : State) (p : Word) :
    readLimbs (view sc s).mem p = readLimbs s.mem p := by
  change readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem sc s.mem) p = _
  simp only [readLimbs, restricted_read64]

noncomputable def Invocation.borrowed {base : Word} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu c.n
  let small := view sc c.cpu
  refine { c with
    cpu := small
    count := (restricted_read64 _ _ _).trans c.count
    loaded := ?_
    countReadable := fun p h => restrict_byte_read (.inl (.inl (.inr h))) (c.countReadable p h)
    stackReadable := fun p h => restrict_byte_read (.inr (.inl h)) (c.stackReadable p h)
    stackWritable := fun p h => restrict_byte_write (.inl h) (c.stackWritable p h)
    valuesReadable := fun p h => restrict_byte_read (.inr (.inr h)) (c.valuesReadable p h)
    valuesWritable := fun p h => restrict_byte_write (.inr h) (c.valuesWritable p h)
    factorReadable := fun p h => restrict_byte_read (.inl (.inl (.inl h))) (c.factorReadable p h)
    fixedReadable := fun r given p h => restrict_byte_read (.inl (.inr ⟨r, given, h⟩)) (c.fixedReadable r given p h)
    factorCanonical := by simpa only [small, readLimbs_view] using c.factorCanonical
    valuesCanonical := fun i h => by simpa only [small, readLimbs_view] using c.valuesCanonical i h
    literalOne := by simpa only [small, readLimbs_view] using c.literalOne
    modulusMatch := by simpa only [small, readLimbs_view] using c.modulusMatch
    inverseMatch := (restricted_read64 _ _ _).trans c.inverseMatch }
  intro tag
  apply code_view (c.loaded tag)
  obtain ⟨r, given, addr, bytes⟩ := code_covers base tag
  intro off fits
  rw [← addr]
  exact .inl (.inr ⟨r, given, caller_region_contains_offset _ (c.fixedValid r given) off (bytes ▸ fits)⟩)

theorem restore_ambient {base : Word} (c : Invocation base) {trace : List InstructionObservation} {out : State}
    (path : LinkedExecution (imageAt base) c.borrowed.cpu trace out)
    (result : Result c.borrowed out) :
    ∃ actual, LinkedExecution (imageAt base) c.cpu trace actual ∧ Result c actual ∧
      ∀ e ∈ trace, CallAccess (scope base c.cpu c.n) (observedAccessEvent e) := by
  obtain ⟨actual, ran, same, frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path path c.cpu
    (show c.borrowed.cpu = view (scope base c.cpu c.n) c.cpu from rfl)
  have expected (i : Nat) : expectedResidue c.borrowed i = expectedResidue c i := by
    change Crypto.Kzg.FrInverse.encodeValue
      (Crypto.Kzg.FrInverse.decodeValue (readLimbs (view _ c.cpu).mem (scalarArea c i).base).value *
        EthLib.Cryptography.Bls.Fr.powNat (Crypto.Kzg.FrInverse.decodeValue (readLimbs (view _ c.cpu).mem (factorArea c.cpu).base).value) i) = _
    rw [readLimbs_view, readLimbs_view]
    rfl
  have values (i : Nat) (fits : i < c.n) :
      (readLimbs actual.mem (scalarArea c i).base).value = expectedResidue c i := by
    have h := result.values i fits
    rw [same, readLimbs_view, expected] at h
    exact h
  have abi : ModeledCPUABI c.cpu actual := by
    rw [same] at result
    exact ⟨result.abi.nonvolatile, result.abi.stack, result.abi.vectors,
      result.abi.fpsr, result.abi.threadPointer⟩
  refine ⟨actual, ran, ⟨values, ?_, abi, ?_, ?_, fun p _ outside => frame p outside⟩,
    path.borrowed_accesses (view_scoped _ _)⟩
  · rw [same] at result
    exact result.pc
  · rw [same] at result
    exact result.zero
  · rw [same] at result
    exact result.live

end Crypto.Kzg.ShiftVals.ARM64
