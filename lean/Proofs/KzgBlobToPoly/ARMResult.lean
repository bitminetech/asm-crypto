import Proofs.KzgBlobToPoly.ARMFinish

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read8 restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.Kzg.FrFromBytes.ARM64 (encode)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu c.n) (fun _ => True)

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  status : out.readReg64 .x0 = BlobToPoly.status (inputs c)
  written : ∀ i < (outputs c).length,
    some (encode (readLimbs out.mem (outputAt c i).base)) = (outputs c)[i]?
  untouched : ∀ i, (outputs c).length ≤ i → i < c.n → ∀ p, (outputAt c i).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scope base c.cpu c.n).protected p → ¬(scope base c.cpu c.n).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p
  returned : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out

noncomputable def borrowedCPU {base : Word} (c : Invocation base) : State :=
  view (scope base c.cpu c.n) c.cpu

private theorem code_covers (base : Word) (s : State) (tag : Image) :
    ∃ r ∈ fixedRegions base s,
      r.base = (imageAt base tag).base ∧ r.bytes = (imageAt base tag).code.length := by
  cases tag with
  | wrapper =>
    exact ⟨⟨base,108⟩, by simp [fixedRegions], rfl, by change 108 = (imageAt 0 .wrapper).code.length; decide +kernel⟩
  | child which =>
    cases which with
    | parser =>
      exact ⟨Child.codeRegion (parserBase base), by simp [fixedRegions], rfl, by
        simp only [imageAt, Child.imageAt, Crypto.Kzg.FrFromBytes.ARM64.codeRegion,
          Crypto.Kzg.FrFromBytes.ARM64.codeImage, Crypto.Poly1305.ARM64.routineImage,
          Crypto.HMACSHA256.ARM64.programAt]
        decide +kernel⟩
    | multiply =>
      exact ⟨Child.multiplyRegion (parserBase base), by simp [fixedRegions], rfl, by
        simp only [imageAt, Child.imageAt, Crypto.Kzg.FrFromBytes.ARM64.multiplyRegion,
          Crypto.Kzg.FrMul.ARM64.program, Crypto.Kzg.FrMul.ARM64.programRegion,
          Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]
        decide +kernel⟩

set_option maxRecDepth 32768 in
noncomputable def Invocation.borrowed {base : Word} (c : Invocation base) : Invocation base :=
  { c with
    cpu := borrowedCPU c
    count := (restricted_read64 _ _ _).trans c.count
    loaded := fun tag => code_view (c.loaded tag) (by
      obtain ⟨r, fixed, address, bytes⟩ := code_covers base c.cpu tag
      intro i fit
      rw [← address]
      exact .inl (.inr ⟨r, fixed, caller_region_contains_offset _ (c.fixedValid _ fixed) i (bytes ▸ fit)⟩))
    stackReadable := fun p h => restrict_byte_read (.inr (.inl h)) (c.stackReadable p h)
    stackWritable := fun p h => restrict_byte_write (.inl h) (c.stackWritable p h)
    outputWritable := fun p h => restrict_byte_write (.inr h) (c.outputWritable p h)
    inputReadable := fun p h => restrict_byte_read (.inl (.inl h)) (c.inputReadable p h)
    fixedReadable := fun r fixed p h => restrict_byte_read (.inl (.inr ⟨r, fixed, h⟩)) (c.fixedReadable r fixed p h)
    radixMatch := by simpa only [borrowedCPU, view, State.setMem, readLimbs, restricted_read64] using c.radixMatch
    constantsMatch := by simpa only [borrowedCPU, view, State.setMem, readLimbs, restricted_read64] using c.constantsMatch
    inverseMatch := (restricted_read64 _ _ _).trans c.inverseMatch }

theorem borrowed_inputs {base : Word} (c : Invocation base) : inputs c.borrowed = inputs c := by
  have vec : inputVector (n := c.n) c.borrowed.cpu.mem (c.borrowed.cpu.readReg64 .x0) =
      inputVector c.cpu.mem (c.cpu.readReg64 .x0) := by
    apply Vector.ext
    intro j hj
    simp only [inputVector, Vector.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (restricted_read8 _ _ _)
  exact congrArg (fun v => List.ofFn (EthLib.Cryptography.Kzg.fieldElementBytes v)) vec

theorem restore_schedule {base : Word} (c : Invocation base) (env : c.Environment)
    {events : List InstructionObservation} {last : State}
    (path : LinkedExecution (imageAt base) c.borrowed.cpu events last) :
    ∃ physical out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
      last = view (scope base c.cpu c.n) physical ∧ CPUProjection physical = CPUProjection out ∧
      SameCellsOn (scope base c.cpu c.n).protected physical.mem out.mem ∧
      (∀ p, ¬(scope base c.cpu c.n).exclusive p → physical.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu c.n) (observedAccessEvent e) := by
  obtain ⟨physical, real, exactView, frame⟩ := restore_linked_path path c.cpu rfl
  have limits := restricted_scope (scope base c.cpu c.n) c.cpu.mem
  have access := path.borrowed_accesses
    (show Crypto.HMACSHA256.ARM64.ScopedPermissions (scope base c.cpu c.n) c.borrowed.cpu.mem from
      ⟨limits.read, limits.exec, limits.write⟩)
  obtain ⟨out, scheduled, regs, cells⟩ := real.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨physical, out, scheduled, exactView, regs, cells, frame, access⟩

theorem scheduled {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out events, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
      events.length ≤ 276 * c.n + 21 ∧ Result c out ∧
      ∀ item ∈ events, CallAccess (scope base c.cpu c.n) (observedAccessEvent item) := by
  obtain ⟨last, events, ran⟩ := serial c.borrowed
  obtain ⟨physical, out, path, exactView, cpu, cells, frame, allowed⟩ := restore_schedule c env ran.path
  have regs (r : Arm64.Reg) : out.readReg64 r = last.readReg64 r := by
    rw [exactView]
    simpa only [projection_read64] using (congrArg (fun u : State => u.readReg64 r) cpu).symm
  have outcome := borrowed_inputs c
  have result : Result c out := by
    refine ⟨(regs _).trans (ran.status.trans (congrArg BlobToPoly.status outcome)), ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro i inside
      have hi := Nat.lt_of_lt_of_le inside (outputs_bounded c)
      have keep := read_limbs_same (value_valid c.outputValid hi) (by change 32 ≤ 32; decide)
        (fun p h => (cells p (.inr (.inr (value_inside c.outputValid hi p h)))).symm)
      change some (encode (readLimbs out.mem (valueArea (c.cpu.readReg64 .x2) c.n i).base)) = _
      rw [keep, ← Parser.readLimbs_view (scope base c.cpu c.n), ← show last.mem = restrictMem _ physical.mem from congrArg State.mem exactView]
      have outEq : outputs c.borrowed = outputs c := congrArg writtenPrefix outcome
      rw [← outEq] at inside ⊢
      exact ran.output.filled i inside
    · intro i after hi p held
      have selected : (scope base c.cpu c.n).exclusive p := .inr (value_inside c.outputValid hi p held)
      have outEq : outputs c.borrowed = outputs c := congrArg writtenPrefix outcome
      rw [← outEq] at after
      have kept := ran.output.untouchedOutput i after hi p held
      rw [exactView] at kept
      change (restrictMem _ physical.mem).cells p = (restrictMem _ c.cpu.mem).cells p at kept
      simp only [Parser.cells_view_exclusive _ _ _ selected] at kept
      exact (cells p (.inr selected)).symm.trans kept
    · intro p held outside
      exact (cells p held).symm.trans (frame p outside)
    · exact (congrArg State.pc cpu).symm.trans ((congrArg State.pc exactView).symm.trans ran.returned)
    · exact (congrArg State.status cpu).symm.trans ((congrArg State.status exactView).symm.trans ran.live)
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · funext i
        exact (regs _).trans (congrFun ran.abi.nonvolatile i)
      · exact (congrArg State.sp cpu).symm.trans ((congrArg State.sp exactView).symm.trans ran.abi.stack)
      · exact (congrArg State.vregs cpu).symm.trans ((congrArg State.vregs exactView).symm.trans ran.abi.vectors)
      · exact (congrArg State.fpsr cpu).symm.trans ((congrArg State.fpsr exactView).symm.trans ran.abi.fpsr)
      · exact (congrArg State.tpidrEl0 cpu).symm.trans ((congrArg State.tpidrEl0 exactView).symm.trans ran.abi.threadPointer)
  exact ⟨out, events, path, ran.bounded, result, allowed⟩

end Crypto.Kzg.BlobToPoly.ARM64
