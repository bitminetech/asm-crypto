import Proofs.KzgShiftVals.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.ShiftVals.ARM64.Nested

open Arm64
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)

private theorem readLimbs_view (sc : BorrowScope) (s : State) (p : Word) :
    readLimbs (view sc s).mem p = readLimbs s.mem p := by
  change readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem sc s.mem) p = _
  simp only [readLimbs, restricted_read64]

variable {base : Word} {parent : BorrowScope}

def CanRead (c : Invocation base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu c.n).protected p → outer.protected p
def CanUse (c : Invocation base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu c.n).exclusive p → outer.exclusive p

private theorem restore {base : Word} (c : Invocation base) {trace : List InstructionObservation} {out : State}
    (path : LinkedExecution (imageAt base) c.borrowed.cpu trace out)
    (result : Result c.borrowed out) :
    ∃ actual, LinkedExecution (imageAt base) c.cpu trace actual ∧ Result c actual ∧
      (∀ p, ¬(scope base c.cpu c.n).exclusive p → actual.mem.cells p = c.cpu.mem.cells p) ∧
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
    frame,path.borrowed_accesses (view_scoped _ _)⟩
  · rw [same] at result
    exact result.pc
  · rw [same] at result
    exact result.zero
  · rw [same] at result
    exact result.live

structure Run (c : Invocation base) (env : BorrowEnvironment parent (fun _ => True))
    (tick : Nat) (fpcr : BitVec 32) (trace : List InstructionObservation) (out : State) : Prop where
  path : LinkedSchedule (imageAt base) env tick c.cpu trace out
  framed : FramedSchedule (imageAt base) env modelStep (modelEnvironment env) tick ⟨c.cpu,fpcr⟩ trace ⟨out,fpcr⟩
  result : Result c out
  kept : ∀ p, parent.protected p → ¬(scope base c.cpu c.n).exclusive p → out.mem.cells p = c.cpu.mem.cells p
  access : ∀ e ∈ trace, CallAccess parent (observedAccessEvent e)

theorem run (c : Invocation base) (env : BorrowEnvironment parent (fun _ => True))
    (tick : Nat) (fpcr : BitVec 32) (protect : CanRead c parent) (use : CanUse c parent)
    {trace : List InstructionObservation} {out : State}
    (path : LinkedExecution (imageAt base) c.borrowed.cpu trace out) (result : Result c.borrowed out) :
    ∃ actual, Run c env tick fpcr trace actual := by
  obtain ⟨serial, execution, value, frozen, grants⟩ := restore c path result
  have safe : ∀ e ∈ trace, CallAccess parent (observedAccessEvent e) := by
    intro e he
    have g := grants e he
    exact ⟨fun p h => protect p (g.1 p h),fun p h => use p (g.2.1 p h),g.2.2⟩
  obtain ⟨actual, walk, cpu, memory⟩ := execution.scheduled_owned env safe tick c.cpu rfl (fun _ _ => rfl)
  have abi := modeled_abi_of_projection c.cpu c.cpu serial actual rfl cpu value.abi
  have kept p held outside := (memory p held).symm.trans (frozen p outside)
  refine ⟨actual, walk, lift_schedule walk fpcr,
    ⟨?_, (congrArg State.pc cpu).symm.trans value.pc, abi, ?_,
      (congrArg State.status cpu).symm.trans value.live, fun p h => kept p (protect p h)⟩, kept, safe⟩
  · intro i fit
    have agree := read_unchanged (scalar_valid c fit) (by change 32 ≤ 32; decide)
      (fun p inside => (memory p (protect p (.inr (.inr (scalar_inside c fit p inside))))).symm)
    exact (congrArg Crypto.P256.ModAdd.Words.value agree).trans (value.values i fit)
  · have eq := congrArg (fun t : State => t.readReg64 .x0) cpu
    exact (by simpa only [projection_read64] using eq.symm : actual.readReg64 .x0 = serial.readReg64 .x0).trans value.zero

end Crypto.Kzg.ShiftVals.ARM64.Nested
